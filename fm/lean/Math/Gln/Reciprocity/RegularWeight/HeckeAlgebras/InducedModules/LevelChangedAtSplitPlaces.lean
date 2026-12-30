import Gln.Reciprocity.RegularWeight.AutomorphicForms.CharacteristicZeroLift.LatticeStatements
import Gln.Reciprocity.RegularWeight.PadicGroups.Parahorics.TaylorWilesParahoric
import Gln.Functoriality.SmallRank.PadicGroups.QuasiSplitUnitaryGroups.Topology
import Gln.Reciprocity.RegularWeight.ClassFieldTheory.RayClassCharacters.Statements
import Gln.Reciprocity.RegularWeight.AutomorphicForms.CharacteristicZeroLift.Substatements
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.CochainTowers.Statements
import Gln.Reciprocity.RegularWeight.AutomorphicForms.SiegelParabolic.GlobalData
import Gln.Reciprocity.RegularWeight.AutomorphicForms.DegreeConcentration.SplitComponents
import Gln.Reciprocity.RegularWeight.AutomorphicForms.SiegelParabolic.FunctionSpaces
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.LevelCochains.FunctionSpaces
import Gln.Reciprocity.RegularWeight.AutomorphicForms.UnitaryLevels.FiniteQuotientContinuity
import Gln.Reciprocity.RegularWeight.Families.Classicality.ConeAnnihilation
import Gln.Reciprocity.RegularWeight.Families.Classicality.IsogeniesOfTowers
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.Towers.AdditiveMaps
import Gln.Reciprocity.RegularWeight.AutomorphicForms.UnitaryLevels.ExactQuotient
section

open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent unitaryProductLevel₂)
open ArithmeticGroupCohomology (IsLev IsTorsionFreeLevel)
open scoped Classical

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace IntegralDuality.ChangedLevelShape
variable [Rank] {L : Fld} [NumberField L] [IsCMField L]

theorem prod_mono {J J' : AutomorphicCohomology.LocalLevelFamily L} (h : ∀ w, J w ≤ J' w) : unitaryProductLevel₂ J ≤ unitaryProductLevel₂ J' :=
  iInf_mono fun w => Subgroup.comap_mono (h w)

theorem shape_of_level_change {l : ℕ} {S₀ S : Finset (Pl L)} {Jt : AutomorphicCohomology.LocalLevelFamily L} (hS : AutomorphicCohomology.LevelShape l S₀ S Jt) (T : Finset (Pl L))
    (hT : ∀ t ∈ T, t ∉ S ∧ cP t ≠ t) (Jn : AutomorphicCohomology.LocalLevelFamily L) (hoff : ∀ w ∉ T, Jn w = Jt w)
    (hon : ∀ w ∈ T, IsOpen (Jn w : Set (GL (Fin (2 * Rank.r)) (Fv L w))) ∧ Jn w ≤ SymplecticTransfer.IntegralGLSubgroup w (Fin (2 * Rank.r)))
    (Sn : Finset (Pl L)) (hSn : ∀ w, w ∈ Sn ↔ w ∈ S ∨ ∃ t ∈ T, w = t ∨ w = cP t) : AutomorphicCohomology.LevelShape l S₀ Sn Jn := by
  have hle : ∀ w, Jn w ≤ Jt w := fun w => by
    by_cases hw : w ∈ T
    · rw [hS.off w (hT w hw).1]; exact (hon w hw).2
    · rw [hoff w hw]
  refine ⟨⟨fun w => ?_, ?_⟩, fun w hw => ?_, fun w hw => ?_, hS.sub.trans fun w hw => (hSn w).2 (Or.inl hw), hS.cj, hS.ov,
    fun g γ hg hγ => hS.neat g γ (prod_mono hle hg) hγ⟩
  · by_cases hw : w ∈ T
    · exact hon w hw
    · rw [hoff w hw]; exact hS.lev.1 w
  · refine (hS.lev.2.union T.finite_toSet).subset fun w hw => ?_
    by_cases h : w ∈ T
    · exact Or.inr h
    · exact Or.inl (by simpa [hoff w h] using hw)
  · have h1 : w ∉ S := fun h => hw ((hSn w).2 (Or.inl h))
    have h2 : w ∉ T := fun h => hw ((hSn w).2 (Or.inr ⟨w, h, Or.inl rfl⟩))
    rw [hoff w h2, hS.off w h1]
  · rcases (hSn w).1 hw with h | ⟨t, ht, h | h⟩
    · exact ⟨(hS.split w h).1, (hSn _).2 (Or.inl (hS.split w h).2)⟩
    · rw [h]; exact ⟨(hT t ht).2, (hSn _).2 (Or.inr ⟨t, ht, Or.inr rfl⟩)⟩
    · rw [h]; refine ⟨?_, (hSn _).2 (Or.inr ⟨t, ht, Or.inl (UnitaryLift.conjPlace_conjPlace₆ t)⟩)⟩
      rw [UnitaryLift.conjPlace_conjPlace₆]; exact fun h' => (hT t ht).2 h'.symm

def levelChangedAt {q : ℕ} (w : Fin q → Pl L) (Jl : ∀ i, Subgroup (AutomorphicComparison.GLv (Fin (2 * Rank.r)) (w i))) (Jt : AutomorphicCohomology.LocalLevelFamily L) : AutomorphicCohomology.LocalLevelFamily L :=
  fun v => if h : ∃ i, w i = v then (h.choose_spec ▸ Jl h.choose : Subgroup (AutomorphicComparison.GLv (Fin (2 * Rank.r)) v)) else Jt v

theorem mem_levelChangedAt_iff {q : ℕ} {w : Fin q → Pl L} (hinj : Function.Injective w) (Jl : ∀ i, Subgroup (AutomorphicComparison.GLv (Fin (2 * Rank.r)) (w i)))
    (Jt : AutomorphicCohomology.LocalLevelFamily L) (i : Fin q) (g : AutomorphicComparison.GLv (Fin (2 * Rank.r)) (w i)) : g ∈ levelChangedAt w Jl Jt (w i) ↔ g ∈ Jl i := by
  have key : ∀ j (e : w j = w i), g ∈ (e ▸ Jl j : Subgroup (AutomorphicComparison.GLv (Fin (2 * Rank.r)) (w i))) ↔ g ∈ Jl i := by
    intro j e; obtain rfl := hinj e; exact Iff.rfl
  unfold levelChangedAt; rw [dif_pos ⟨i, rfl⟩]; exact key _ _

theorem levelChangedAt_apply {q : ℕ} {w : Fin q → Pl L} (hinj : Function.Injective w) (Jl : ∀ i, Subgroup (AutomorphicComparison.GLv (Fin (2 * Rank.r)) (w i)))
    (Jt : AutomorphicCohomology.LocalLevelFamily L) (i : Fin q) : levelChangedAt w Jl Jt (w i) = Jl i := Subgroup.ext fun g => mem_levelChangedAt_iff hinj Jl Jt i g

theorem levelChangedAt_of_ne {q : ℕ} (w : Fin q → Pl L) (Jl : ∀ i, Subgroup (AutomorphicComparison.GLv (Fin (2 * Rank.r)) (w i))) (Jt : AutomorphicCohomology.LocalLevelFamily L) (v : Pl L)
    (hv : ∀ i, v ≠ w i) : levelChangedAt w Jl Jt v = Jt v := dif_neg fun ⟨i, h⟩ => hv i h.symm

theorem shape_changedLevel {l : ℕ} {S₀ S : Finset (Pl L)} {Jt : AutomorphicCohomology.LocalLevelFamily L} (hS : AutomorphicCohomology.LevelShape l S₀ S Jt) {q : ℕ} (w : Fin q → Pl L)
    (hinj : Function.Injective w) (Jl : ∀ i, Subgroup (AutomorphicComparison.GLv (Fin (2 * Rank.r)) (w i)))
    (hJl : ∀ i, IsOpen (Jl i : Set (GL (Fin (2 * Rank.r)) (Fv L (w i)))) ∧ Jl i ≤ SymplecticTransfer.IntegralGLSubgroup (w i) (Fin (2 * Rank.r)))
    (hw : ∀ i, w i ∉ S ∧ cP (w i) ≠ w i) (Sn : Finset (Pl L)) (hSn : ∀ v, v ∈ Sn ↔ v ∈ S ∨ ∃ i, v = w i ∨ v = cP (w i)) :
    AutomorphicCohomology.LevelShape l S₀ Sn (levelChangedAt w Jl Jt) := by
  refine shape_of_level_change hS (Finset.univ.image w) (fun t ht => ?_) _ (fun v hv => levelChangedAt_of_ne w Jl Jt v fun i e => hv ?_) (fun v hv => ?_) Sn
    fun v => ?_
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 ht; exact hw i
  · rw [e]; exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hv; rw [levelChangedAt_apply hinj]; exact hJl i
  · rw [hSn]
    refine or_congr_right ⟨fun ⟨i, h⟩ => ⟨w i, Finset.mem_image_of_mem _ (Finset.mem_univ i), h⟩, fun ⟨t, ht, h⟩ => ?_⟩
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 ht; exact ⟨i, h⟩

theorem shp_levJ_iwahoriPowerSubgroup {l : ℕ} {S₀ S : Finset (Pl L)} {Jt : AutomorphicCohomology.LocalLevelFamily L} (hS : AutomorphicCohomology.LevelShape l S₀ S Jt) {q : ℕ} (w : Fin q → Pl L)
    (hinj : Function.Injective w) (n : ℕ) (hw : ∀ i, w i ∉ S ∧ cP (w i) ≠ w i) (Sn : Finset (Pl L))
    (hSn : ∀ v, v ∈ Sn ↔ v ∈ S ∨ ∃ i, v = w i ∨ v = cP (w i)) :
    AutomorphicCohomology.LevelShape l S₀ Sn (levelChangedAt w (fun i => NormFunctor.IwahoriPowerSubgroup (v := w i) (2 * Rank.r) (l ^ n)) Jt) :=
  shape_changedLevel hS w hinj _ (fun i => ⟨WeightedShifting.IwahoriPowerSubgroupOpenCompact.isOpen_kone _, WeightedShifting.ParahoricBlockLemmas.iwahoriPowerSubgroup_le₃ _⟩) hw Sn hSn
end IntegralDuality.ChangedLevelShape
end
end
section

open ChangeOfWeight CategoryTheory Classicality
open scoped Classical

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace IntegralDuality.FunctionModelKernelOperator
variable {A R Γ G 𝒢 σ : Type} [CommRing A] [CommRing R] [Group Γ] [Group G] [Group 𝒢]

structure FnId (P : HeckeMonoidDatum Γ 𝒢 σ) (F : ModuleCat.{0} A ⥤ Rep.{0} R Γ) (a : FiniteCoefficientModule A P.Δ) (ι : Γ →* G) (K' : Subgroup G)
    (e : FX P F a →+ (G → a.X)) : Prop where
  inj : Function.Injective e
  rng : ∀ φ, φ ∈ Set.range e ↔ ∀ k ∈ K', ∀ z, φ (z * k) = φ z
  nat : ∀ (u : a.X →ₗ[A] a.X) x z, e (fm F u x) z = u (e x z)
  act : ∀ γ x z, e ((F.obj (ModuleCat.of A a.X)).ρ γ x) z = e x (ι γ⁻¹ * z)

structure SecD (P : HeckeMonoidDatum Γ 𝒢 σ) (ι : Γ →* G) (K' : Subgroup G) (jp : G →* 𝒢) (sp : 𝒢 →* G) : Prop where
  iot : P.ι = jp.comp ι
  sec : ∀ y, jp (sp y) = y
  spK : ∀ y, sp y ∈ K'
  cm : ∀ y g, jp g = 1 → Commute (sp y) g

def kap (P : HeckeMonoidDatum Γ 𝒢 σ) (a : FiniteCoefficientModule A P.Δ) (jp : G →* 𝒢) (K : Subgroup G) (hK : ∀ k ∈ K, jp k ∈ P.K) :
    Representation A K a.X :=
  a.act.comp { toFun := fun k => ⟨jp k.1, P.le _ (hK _ k.2)⟩
               map_one' := Subtype.ext (map_one jp)
               map_mul' := fun x y => Subtype.ext (map_mul jp _ _) }

theorem kap_apply (P : HeckeMonoidDatum Γ 𝒢 σ) (a : FiniteCoefficientModule A P.Δ) (jp : G →* 𝒢) (K : Subgroup G) (hK : ∀ k ∈ K, jp k ∈ P.K) (k : K) :
    kap P a jp K hK k = a.act ⟨jp k.1, P.le _ (hK _ k.2)⟩ := rfl

def ev (P : HeckeMonoidDatum Γ 𝒢 σ) (F : ModuleCat.{0} A ⥤ Rep.{0} R Γ) (a : FiniteCoefficientModule A P.Δ) (e : FX P F a →+ (G → a.X)) (jp : G →* 𝒢) :
    (indRep P F a).V →+ (G → a.X) where
  toFun f g := e ((show IndS P F a from f).1 (jp g)) g
  map_zero' := funext fun g => by
    show e (0 : FX P F a) g = 0
    rw [map_zero]; rfl
  map_add' f f' := funext fun g => by
    show e ((show IndS P F a from f).1 (jp g) + (show IndS P F a from f').1 (jp g)) g = _
    rw [map_add]; rfl

theorem ev_apply (P : HeckeMonoidDatum Γ 𝒢 σ) (F : ModuleCat.{0} A ⥤ Rep.{0} R Γ) (a : FiniteCoefficientModule A P.Δ) (e : FX P F a →+ (G → a.X))
    (jp : G →* 𝒢) (f : (indRep P F a).V) (g : G) : ev P F a e jp f g = e ((show IndS P F a from f).1 (jp g)) g := rfl

variable [Algebra A R] {P : HeckeMonoidDatum Γ 𝒢 σ} {F : ModuleCat.{0} A ⥤ Rep.{0} R Γ} {a : FiniteCoefficientModule A P.Δ} {ι : Γ →* G} {K' K : Subgroup G}
  {e : FX P F a →+ (G → a.X)} {jp : G →* 𝒢} {sp : 𝒢 →* G}

theorem apply_mul_commutingSection (he : FnId P F a ι K' e) (hs : SecD P ι K' jp sp) (v : FX P F a) (z : G) (y : 𝒢) : e v (z * sp y) = e v z :=
  ((he.rng _).1 ⟨v, rfl⟩) _ (hs.spK y) z

theorem decomp (hs : SecD P ι K' jp sp) (x : 𝒢) (z : G) : sp x * ((sp (jp z))⁻¹ * z) = z * sp ((jp z)⁻¹ * x) := by
  have hw : jp ((sp (jp z))⁻¹ * z) = 1 := by rw [map_mul, map_inv, hs.sec, inv_mul_cancel]
  have hc := (hs.cm ((jp z)⁻¹ * x) _ hw).eq
  calc sp x * ((sp (jp z))⁻¹ * z) = sp (jp z) * (sp ((jp z)⁻¹ * x) * ((sp (jp z))⁻¹ * z)) := by
        rw [← mul_assoc (sp (jp z)) (sp ((jp z)⁻¹ * x)), ← map_mul, mul_inv_cancel_left]
    _ = z * sp ((jp z)⁻¹ * x) := by rw [hc, ← mul_assoc, mul_inv_cancel_left]

theorem act_one (a : FiniteCoefficientModule A P.Δ) (h : (1 : 𝒢) ∈ P.Δ) (v : a.X) : a.act ⟨1, h⟩ v = v := by
  rw [show (⟨1, h⟩ : P.Δ) = 1 from rfl, map_one]; rfl

theorem act_eq (a : FiniteCoefficientModule A P.Δ) (x : P.Δ) (h : (x : 𝒢) = 1) (v : a.X) : a.act x v = v := by
  rw [show x = 1 from Subtype.ext h, map_one]; rfl

theorem act_inv (a : FiniteCoefficientModule A P.Δ) (x y : P.Δ) (h : (x : 𝒢) * y = 1) (v : a.X) : a.act x (a.act y v) = v := by
  rw [← Module.End.mul_apply, ← map_mul, show x * y = 1 from Subtype.ext h, map_one]; rfl

theorem e_K (he : FnId P F a ι K' e) (v : FX P F a) (z k : G) (hk : k ∈ K') : e v (z * k) = e v z :=
  ((he.rng _).1 ⟨v, rfl⟩) k hk z

theorem ind_eq (f : (indRep P F a).V) (he : FnId P F a ι K' e) (x k : 𝒢) (hk : k ∈ P.K) (z : G) :
    e ((show IndS P F a from f).1 x) z = a.act ⟨k, P.le k hk⟩ (e ((show IndS P F a from f).1 (x * k)) z) := by
  rw [← he.nat, (show IndS P F a from f).2 k hk x]

theorem smul_val (c : MvPolynomial σ R) (f : (indRep P F a).V) :
    (show IndS P F a from c • f).1 = (indA P F a c (show IndS P F a from f)).1 := rfl

theorem C_val (t : R) (f : (indRep P F a).V) (y : 𝒢) :
    (show IndS P F a from (MvPolynomial.C t : MvPolynomial σ R) • f).1 y = t • (show IndS P F a from f).1 y := by
  rw [smul_val, ← MvPolynomial.algebraMap_eq, AlgHom.commutes, Module.algebraMap_end_apply]; rfl

theorem indM_indRep (he : FnId P F a ι K' e) (hs : SecD P ι K' jp sp) (hsm : ∀ (c : A) (v : FX P F a), algebraMap A R c • v = fm F (c • LinearMap.id) v)
    (hK : ∀ g, g ∈ K ↔ g ∈ K' ∧ jp g ∈ P.K) :
    AutomorphicCohomology.IsInducedFunctionModule ι K (kap P a jp K fun k hk => ((hK k).1 hk).2) (indRep P F a) (ev P F a e jp) := by
  have hK1 : ∀ k ∈ K, jp k ∈ P.K := fun k hk => ((hK k).1 hk).2
  refine ⟨?_, ?_, ?_, ?_⟩
  ·
    intro f f' hff
    have key : ∀ x z, e ((show IndS P F a from f).1 x) z = e ((show IndS P F a from f').1 x) z := fun x z => by
      have h1 := congrFun hff (sp x * ((sp (jp z))⁻¹ * z))
      have hj : jp (sp x * ((sp (jp z))⁻¹ * z)) = x := by rw [map_mul, map_mul, map_inv, hs.sec, hs.sec]; group
      rw [ev_apply, ev_apply, hj, decomp hs, apply_mul_commutingSection he hs, apply_mul_commutingSection he hs] at h1
      exact h1
    exact Subtype.ext (funext fun x => he.inj (funext fun z => key x z))
  · intro φ
    constructor
    · rintro ⟨f, rfl⟩ k g
      have hk := (hK k.1).1 k.2
      rw [ev_apply, ev_apply, kap_apply, map_mul, e_K he _ _ _ hk.1,
        ind_eq f he (jp g) (jp k) hk.2 g, act_inv]
      simp
    · intro hφ
      have hψ : ∀ x, (fun z => φ (sp x * ((sp (jp z))⁻¹ * z))) ∈ Set.range e := fun x => (he.rng _).2 fun k hk z => by
        show φ (sp x * ((sp (jp (z * k)))⁻¹ * (z * k))) = φ (sp x * ((sp (jp z))⁻¹ * z))
        have hw : jp ((sp (jp z))⁻¹ * z) = 1 := by rw [map_mul, map_inv, hs.sec, inv_mul_cancel]
        have hk0 : (sp (jp k))⁻¹ * k ∈ K := (hK _).2 ⟨mul_mem (inv_mem (hs.spK _)) hk, by
          rw [map_mul, map_inv, hs.sec, inv_mul_cancel]; exact one_mem _⟩
        have hc := (hs.cm (jp k)⁻¹ _ hw).eq
        rw [map_inv] at hc
        have heq : sp x * ((sp (jp (z * k)))⁻¹ * (z * k)) = sp x * ((sp (jp z))⁻¹ * z) * ((sp (jp k))⁻¹ * k) := by
          rw [map_mul, map_mul, mul_inv_rev]
          calc sp x * ((sp (jp k))⁻¹ * (sp (jp z))⁻¹ * (z * k)) = sp x * (((sp (jp k))⁻¹ * ((sp (jp z))⁻¹ * z)) * k) := by group
            _ = sp x * (((sp (jp z))⁻¹ * z * (sp (jp k))⁻¹) * k) := by rw [hc]
            _ = _ := by group
        rw [heq, hφ ⟨_, hk0⟩, kap_apply, act_eq]
        simp [hs.sec]
      choose v hv using hψ
      have hvI : ∀ k (hk : k ∈ P.K) x, fm F (a.act ⟨k, P.le k hk⟩) (v (x * k)) = v x := fun k hk x => he.inj (funext fun z => by
        have hw : jp ((sp (jp z))⁻¹ * z) = 1 := by rw [map_mul, map_inv, hs.sec, inv_mul_cancel]
        have hspk : sp k ∈ K := (hK _).2 ⟨hs.spK k, by rw [hs.sec]; exact hk⟩
        rw [he.nat, hv, hv]
        dsimp only
        rw [map_mul, mul_assoc, (hs.cm k _ hw).eq, ← mul_assoc, hφ ⟨_, hspk⟩, kap_apply, act_inv]
        simp [hs.sec])
      refine ⟨(show (indRep P F a).V from (⟨v, fun k hk x => hvI k hk x⟩ : IndS P F a)), funext fun g => ?_⟩
      show e (v (jp g)) g = φ g
      rw [hv]; dsimp only; rw [mul_inv_cancel_left]
  · intro γ f g
    rw [ev_apply, ev_apply]
    show e ((F.obj (ModuleCat.of A a.X)).ρ γ ((show IndS P F a from f).1 (P.ι γ⁻¹ * jp g))) g = _
    rw [he.act, hs.iot, MonoidHom.comp_apply, ← map_mul, map_inv]
  · intro c f
    funext g
    rw [ev_apply, Pi.smul_apply, ev_apply, smul_val, IsScalarTower.algebraMap_apply A R (MvPolynomial σ R), MvPolynomial.algebraMap_eq,
      ← MvPolynomial.algebraMap_eq, AlgHom.commutes, Module.algebraMap_end_apply]
    show e (algebraMap A R c • (show IndS P F a from f).1 (jp g)) g = _
    rw [hsm, he.nat]; rfl

theorem multiset_sum_single_one_apply (q : G → G) (u : G → a.X) (X : Multiset G) :
    ((X.map fun h => Finsupp.single (q h) (1 : Module.End A a.X)).sum.sum fun h B => B (u h)) = (X.map fun h => u (q h)).sum := by
  induction X using Multiset.induction_on with
  | empty => simp
  | cons h X ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by simp),
      Finsupp.sum_single_index (by simp), ih]
    simp

theorem ev_ker (he : FnId P F a ι K' e) (hs : SecD P ι K' jp sp) (Z : 𝒢 →₀ Module.End A a.X) (β : indRep P F a ⟶ indRep P F a)
    (hβ : IsKer P F a Z β) (x : (indRep P F a).V) (g : G) :
    ev P F a e jp (β.hom x) g = Z.sum fun y φ => φ (ev P F a e jp x (g * sp y)) := by
  rw [ev_apply]
  show e ((show IndS P F a from β.hom x).1 (jp g)) g = _
  rw [hβ x]
  unfold kernelConvolution
  unfold Finsupp.sum
  rw [map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun y _ => ?_
  dsimp only
  rw [he.nat, ev_apply, map_mul, hs.sec, apply_mul_commutingSection he hs]

theorem kerOp (he : FnId P F a ι K' e) (hs : SecD P ι K' jp sp) (t : R) (X : Multiset G)
    (ht : ∀ x z, e (t • x) z = (X.map fun h => e x (z * h)).sum) :
    AutomorphicCohomology.KerOp (Λ := A) (indRep P F a) (ev P F a e jp) (MvPolynomial.C t)
      (X.map fun h => Finsupp.single ((sp (jp h))⁻¹ * h) (1 : Module.End A a.X)).sum := by
  intro x g
  rw [ev_apply, C_val, ht, multiset_sum_single_one_apply]
  congr 1
  refine Multiset.map_congr rfl fun h _ => ?_
  have hw : jp ((sp (jp h))⁻¹ * h) = 1 := by rw [map_mul, map_inv, hs.sec, inv_mul_cancel]
  have h1 : g * h = g * ((sp (jp h))⁻¹ * h) * sp (jp h) := by
    rw [mul_assoc, ← (hs.cm _ _ hw).eq, mul_inv_cancel_left]
  have h2 : jp (g * ((sp (jp h))⁻¹ * h)) = jp g := by rw [map_mul, hw, mul_one]
  rw [h1, apply_mul_commutingSection he hs, ev_apply, h2]

theorem kerOp_one (he : FnId P F a ι K' e) (hs : SecD P ι K' jp sp) (t : R) (X : Multiset G) (hX : ∀ h ∈ X, jp h = 1)
    (ht : ∀ x z, e (t • x) z = (X.map fun h => e x (z * h)).sum) :
    AutomorphicCohomology.KerOp (Λ := A) (indRep P F a) (ev P F a e jp) (MvPolynomial.C t)
      (X.map fun h => Finsupp.single h (1 : Module.End A a.X)).sum := by
  have e1 : (X.map fun h => Finsupp.single ((sp (jp h))⁻¹ * h) (1 : Module.End A a.X)) = X.map fun h => Finsupp.single h 1 :=
    Multiset.map_congr rfl fun h hh => by rw [hX h hh, map_one, inv_one, one_mul]
  rw [← e1]
  exact kerOp he hs t X ht
end IntegralDuality.FunctionModelKernelOperator
end
end
section

open ChangeOfWeight CategoryTheory Classicality
open scoped Classical

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace IntegralDuality.QuotientSection
variable {A R Γ H G 𝒢 σ : Type} [CommRing A] [CommRing R] [Group Γ] [Group H] [Group G] [Group 𝒢]

def qe {Δ : Type} [Monoid Δ] (a : FiniteCoefficientModule A Δ) (I : Ideal A) (hI : (I • ⊤ : Submodule A a.X) = ⊥) :
    ((moduleReductionFunctor I).obj (ModuleCat.of A a.X)) ≃+ a.X := (Submodule.quotEquivOfEqBot (I • ⊤ : Submodule A a.X) hI).toAddEquiv

theorem quotientEquiv_mk₃ {Δ : Type} [Monoid Δ] (a : FiniteCoefficientModule A Δ) (I : Ideal A) (hI : (I • ⊤ : Submodule A a.X) = ⊥) (x : a.X) :
    qe a I hI (Submodule.Quotient.mk x) = x := rfl

def eQ (P : HeckeMonoidDatum Γ 𝒢 σ) (F : ModuleCat.{0} A ⥤ Rep.{0} R Γ) (a : FiniteCoefficientModule A P.Δ) (I : Ideal A) (hI : (I • ⊤ : Submodule A a.X) = ⊥)
    (e0 : FX P F a →+ (G → (moduleReductionFunctor I).obj (ModuleCat.of A a.X))) : FX P F a →+ (G → a.X) where
  toFun x z := qe a I hI (e0 x z)
  map_zero' := funext fun z => by simp
  map_add' x y := funext fun z => by simp

theorem eQ_apply (P : HeckeMonoidDatum Γ 𝒢 σ) (F : ModuleCat.{0} A ⥤ Rep.{0} R Γ) (a : FiniteCoefficientModule A P.Δ) (I : Ideal A)
    (hI : (I • ⊤ : Submodule A a.X) = ⊥) (e0 : FX P F a →+ (G → (moduleReductionFunctor I).obj (ModuleCat.of A a.X))) (x z) :
    eQ P F a I hI e0 x z = qe a I hI (e0 x z) := rfl

theorem fnId_of_reduction (P : HeckeMonoidDatum Γ 𝒢 σ) (F : ModuleCat.{0} A ⥤ Rep.{0} R Γ) (a : FiniteCoefficientModule A P.Δ) (ι : Γ →* G) (j : H →* G) (L : Subgroup H)
    (I : Ideal A) (hI : (I • ⊤ : Submodule A a.X) = ⊥) (e0 : FX P F a →+ (G → (moduleReductionFunctor I).obj (ModuleCat.of A a.X)))
    (inj : Function.Injective e0) (rng : ∀ f, f ∈ Set.range e0 ↔ ∀ k ∈ L, ∀ z, f (z * (j k)⁻¹) = f z)
    (nat : ∀ (u : a.X →ₗ[A] a.X) x z, e0 (fm F u x) z = ((moduleReductionFunctor I).map (ModuleCat.ofHom u)).hom (e0 x z))
    (act : ∀ γ x z, e0 ((F.obj (ModuleCat.of A a.X)).ρ γ x) z = e0 x (ι γ⁻¹ * z)) :
    IntegralDuality.FunctionModelKernelOperator.FnId P F a ι (L.map j) (eQ P F a I hI e0) := by
  refine ⟨fun x y hxy => inj (funext fun z => (qe a I hI).injective (congrFun hxy z)), fun φ => ⟨?_, ?_⟩, ?_, ?_⟩
  · rintro ⟨x, rfl⟩ k hk z
    obtain ⟨k0, hk0, rfl⟩ := Subgroup.mem_map.1 hk
    have := (rng _).1 ⟨x, rfl⟩ k0⁻¹ (inv_mem hk0) z
    rw [map_inv, inv_inv] at this
    rw [eQ_apply, eQ_apply, this]
  · intro hφ
    obtain ⟨x, hx⟩ := (rng fun z => (qe a I hI).symm (φ z)).2 fun k hk z => by
      rw [hφ _ (Subgroup.mem_map.2 ⟨k⁻¹, inv_mem hk, map_inv j k⟩) z]
    exact ⟨x, funext fun z => by rw [eQ_apply, hx]; simp⟩
  · intro u x z
    rw [eQ_apply, eQ_apply, nat]
    obtain ⟨y, hy⟩ := Submodule.Quotient.mk_surjective _ (e0 x z)
    rw [← hy]; rfl
  · intro γ x z
    rw [eQ_apply, eQ_apply, act]

theorem opQ (P : HeckeMonoidDatum Γ 𝒢 σ) (F : ModuleCat.{0} A ⥤ Rep.{0} R Γ) (a : FiniteCoefficientModule A P.Δ) (j : H →* G) (I : Ideal A)
    (hI : (I • ⊤ : Submodule A a.X) = ⊥) (e0 : FX P F a →+ (G → (moduleReductionFunctor I).obj (ModuleCat.of A a.X))) (t : R) (X : Multiset H)
    (hop : ∀ x z, e0 (t • x) z = (X.map fun h => e0 x (z * (j h⁻¹)⁻¹)).sum) (x : FX P F a) (z : G) :
    eQ P F a I hI e0 (t • x) z = ((X.map j).map fun h => eQ P F a I hI e0 x (z * h)).sum := by
  rw [eQ_apply, hop, map_multiset_sum, Multiset.map_map, Multiset.map_map]
  congr 1
  refine Multiset.map_congr rfl fun y _ => ?_
  simp [eQ_apply]

theorem secOf {ιw : Type} {Hw : ιw → Type} [∀ w, Group (Hw w)] (c : ∀ w, G →* Hw w)
    (hinj : ∀ g g', (∀ w, c w g = c w g') → g = g') (S : Set ιw) (pr : G →* G)
    (hpr : ∀ g w, c w (pr g) = if w ∈ S then c w g else 1) (jp : G →* 𝒢) (hsur : Function.Surjective jp)
    (hker : ∀ g, jp g = 1 ↔ ∀ w ∈ S, c w g = 1) :
    ∃ sp : 𝒢 →* G, (∀ y, jp (sp y) = y) ∧ (∀ y, ∀ w ∉ S, c w (sp y) = 1) ∧ (∀ y w, w ∈ S → c w (sp y) = c w (Function.surjInv hsur y)) ∧
      ∀ y g, jp g = 1 → Commute (sp y) g := by
  have key : ∀ g g', jp g = jp g' → pr g = pr g' := fun g g' h => hinj _ _ fun w => by
    rw [hpr, hpr]
    split_ifs with hw
    · have h1 : jp (g⁻¹ * g') = 1 := by rw [map_mul, map_inv, h, inv_mul_cancel]
      have := (hker _).1 h1 w hw
      rw [map_mul, map_inv, inv_mul_eq_one] at this
      exact this
    · rfl
  have hjp : ∀ g, jp (pr g) = jp g := fun g => by
    have : jp (g⁻¹ * pr g) = 1 := (hker _).2 fun w hw => by rw [map_mul, map_inv, hpr, if_pos hw, inv_mul_cancel]
    rw [map_mul, map_inv, inv_mul_eq_one] at this
    exact this.symm
  let s := Function.surjInv hsur
  have hs : ∀ y, jp (s y) = y := Function.surjInv_eq hsur
  refine ⟨{ toFun := fun y => pr (s y)
            map_one' := by rw [key (s 1) 1 (by rw [hs, map_one]), map_one]
            map_mul' := fun y y' => by rw [key (s (y * y')) (s y * s y') (by rw [map_mul, hs, hs, hs]), map_mul] },
    fun y => by show jp (pr (s y)) = y; rw [hjp, hs], fun y w hw => by show c w (pr (s y)) = 1; rw [hpr, if_neg hw],
    fun y w hw => by show c w (pr (s y)) = _; rw [hpr, if_pos hw], fun y g hg => hinj _ _ fun w => ?_⟩
  show c w (pr (s y) * g) = c w (g * pr (s y))
  rw [map_mul, map_mul, hpr]
  split_ifs with hw
  · rw [(hker g).1 hg w hw, one_mul, mul_one]
  · rw [one_mul, mul_one]
end IntegralDuality.QuotientSection
end
end
section

open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions (Fld)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent unitaryProductLevel₂)
open Classicality
open scoped Classical

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace IntegralDuality.UnitaryLevelSectionAtL
variable [Rank] {L : Fld} [NumberField L] [IsCMField L]

theorem mem_prod {J : AutomorphicCohomology.LocalLevelFamily L} {g : UUa L} : g ∈ unitaryProductLevel₂ J ↔ ∀ w, unitaryLocalComponent w g ∈ J w := by
  simp [unitaryProductLevel₂, Subgroup.mem_iInf]

variable {l q : ℕ} {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData L l q U} {S S₀ : Finset (Pl L)} {Jt : AutomorphicCohomology.LocalLevelFamily L}
  {𝒬 : GlobalLevelData Λ (2 * Rank.r) (hU l S Jt)} {ix : ∀ n, 𝒬.I n → Pl L × ℕ} {𝒢 σ : Type} [Group 𝒢] {P : HeckeMonoidDatum (UUq L) 𝒢 σ}
  {jp : UUa L →* 𝒢}

theorem mem_hU_of_mem_prodUU {g : UUa L} (hg : g ∈ unitaryProductLevel₂ Jt) : g ∈ hU l S Jt := by
  unfold hU; rw [mem_prod]; intro w; split_ifs
  · exact mem_prod.1 hg w
  · exact Subgroup.mem_top _

theorem levEq (hd : UnitaryGlobalData 𝒬 ix) (hS : AutomorphicCohomology.LevelShape l S₀ S Jt) (hA : UnitaryDataAtPrime l jp Jt P) (n : ℕ)
    (Jl : ∀ i, Subgroup (AutomorphicComparison.GLv (Fin (2 * Rank.r)) (Λ.w n i))) (hJl : ∀ i, Jl i ≤ SymplecticTransfer.IntegralGLSubgroup (Λ.w n i) (Fin (2 * Rank.r)))
    (g : UUa L) : g ∈ unitaryProductLevel₂ (IntegralDuality.ChangedLevelShape.levelChangedAt (Λ.w n) Jl Jt) ↔
      g ∈ ((𝒬.D n).lev (Subgroup.pi Set.univ Jl)).map (hU l S Jt).subtype ∧ jp g ∈ P.K := by
  have hle : ∀ w, IntegralDuality.ChangedLevelShape.levelChangedAt (Λ.w n) Jl Jt w ≤ Jt w := fun w => by
    by_cases h : ∃ i, w = Λ.w n i
    · obtain ⟨i, rfl⟩ := h
      rw [IntegralDuality.ChangedLevelShape.levelChangedAt_apply (hd.inj n), hS.off _ (hd.off n i).1]; exact hJl i
    · rw [IntegralDuality.ChangedLevelShape.levelChangedAt_of_ne _ _ _ _ fun i e => h ⟨i, e⟩]
  constructor
  · intro hg
    have hgt := IntegralDuality.ChangedLevelShape.prod_mono hle hg
    obtain ⟨h1, h2⟩ := (hA.lev g).1 hgt
    refine ⟨Subgroup.mem_map.2 ⟨⟨g, mem_hU_of_mem_prodUU hgt⟩, ⟨?_, ?_⟩, rfl⟩, h2⟩
    · show _ ∈ 𝒬.K
      rw [hd.K]; exact Subgroup.mem_subgroupOf.2 h1
    · refine Subgroup.mem_comap.2 ((Subgroup.mem_pi Set.univ).2 fun i _ => ?_)
      rw [hd.proj]; exact (IntegralDuality.ChangedLevelShape.mem_levelChangedAt_iff (hd.inj n) _ _ i _).1 (mem_prod.1 hg (Λ.w n i))
  · rintro ⟨hg, hjp⟩
    obtain ⟨x, ⟨hxK, hxp⟩, rfl⟩ := Subgroup.mem_map.1 hg
    have hK : x ∈ 𝒬.K := hxK
    rw [hd.K] at hK
    have hgt : x.1 ∈ unitaryProductLevel₂ Jt := (hA.lev _).2 ⟨Subgroup.mem_subgroupOf.1 hK, hjp⟩
    refine mem_prod.2 fun w => ?_
    by_cases h : ∃ i, w = Λ.w n i
    · obtain ⟨i, rfl⟩ := h
      refine (IntegralDuality.ChangedLevelShape.mem_levelChangedAt_iff (hd.inj n) _ _ i _).2 ?_
      have := (Subgroup.mem_pi Set.univ).1 (Subgroup.mem_comap.1 hxp) i (Set.mem_univ _)
      rwa [hd.proj] at this
    · rw [IntegralDuality.ChangedLevelShape.levelChangedAt_of_ne _ _ _ _ fun i e => h ⟨i, e⟩]; exact mem_prod.1 hgt w

theorem mem_lev (hd : UnitaryGlobalData 𝒬 ix) (hS : AutomorphicCohomology.LevelShape l S₀ S Jt) (hS₀ : (S₀ : Set (Pl L)) = UnitaryTraceFormula.ovP L l) (n : ℕ)
    (Jl : ∀ i, Subgroup (AutomorphicComparison.GLv (Fin (2 * Rank.r)) (Λ.w n i))) (g : UUa L) (hg : ∀ w ∉ UnitaryTraceFormula.ovP L l, unitaryLocalComponent w g = 1) :
    g ∈ ((𝒬.D n).lev (Subgroup.pi Set.univ Jl)).map (hU l S Jt).subtype := by
  have hgH : g ∈ hU l S Jt := by
    unfold hU; rw [mem_prod]; intro w; split_ifs with h
    · rw [hg w h.2]; exact one_mem _
    · exact Subgroup.mem_top _
  refine Subgroup.mem_map.2 ⟨⟨g, hgH⟩, ⟨?_, ?_⟩, rfl⟩
  · show _ ∈ 𝒬.K
    rw [hd.K]; refine Subgroup.mem_subgroupOf.2 ?_
    unfold levelFullAtPrime; rw [mem_prod]; intro w; split_ifs with h
    · exact Subgroup.mem_top _
    · rw [hg w h]; exact one_mem _
  · refine Subgroup.mem_comap.2 ((Subgroup.mem_pi Set.univ).2 fun i _ => ?_)
    have hw : Λ.w n i ∉ UnitaryTraceFormula.ovP L l := fun h => (hd.off n i).1 (hS.sub (by rw [← Finset.mem_coe, hS₀]; exact h))
    rw [hd.proj, show unitaryLocalComponent (Λ.w n i) g = 1 from hg _ hw]; exact one_mem _

theorem exists_section_unitary (hA : UnitaryDataAtPrime l jp Jt P) (hS₀ : (S₀ : Set (Pl L)) = UnitaryTraceFormula.ovP L l) (pr : UUa L →* UUa L)
    (hpr : ∀ g w, unitaryLocalComponent w (pr g) = if w ∈ S₀ then unitaryLocalComponent w g else 1) :
    ∃ sp : 𝒢 →* UUa L, (∀ y, jp (sp y) = y ∧ ∀ w ∉ UnitaryTraceFormula.ovP L l, unitaryLocalComponent w (sp y) = 1) ∧ ∀ y g, jp g = 1 → Commute (sp y) g := by
  obtain ⟨sp, h1, h2, -, h4⟩ := IntegralDuality.QuotientSection.secOf (fun w => unitaryLocalComponent w) (fun g g' h => AutomorphicCohomology.SplitPairComponents.adelicUnitary_ext₂ h) (UnitaryTraceFormula.ovP L l) pr
    (fun g w => by rw [hpr]; exact if_congr (by rw [← Finset.mem_coe, hS₀]) rfl rfl) jp hA.sur
    (fun g => by rw [hA.ker])
  exact ⟨sp, fun y => ⟨h1 y, h2 y⟩, h4⟩
end IntegralDuality.UnitaryLevelSectionAtL
end
end
section

open ChangeOfWeight CategoryTheory Classicality NormFunctor
open scoped Classical

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace IntegralDuality.CosetRepresentativeAction

theorem reps {H : Type} [Group H] (U V : Subgroup H) (hf : Finite (U ⧸ TameTaylorWilesSystems.cap U V 1)) :
    ∃ Y : Finset H, (∀ k ∈ U, ∃! y, y ∈ Y ∧ y⁻¹ * k ∈ V) ∧ ∀ y ∈ Y, y ∈ U := by
  have hC : ∀ u : U, u ∈ TameTaylorWilesSystems.cap U V 1 ↔ (u : H) ∈ V := fun u => by
    simp [TameTaylorWilesSystems.cap, Subgroup.mem_subgroupOf]
  letI := Fintype.ofFinite (U ⧸ TameTaylorWilesSystems.cap U V 1)
  refine ⟨Finset.univ.image fun c : U ⧸ TameTaylorWilesSystems.cap U V 1 => ((Quotient.out c : U) : H), fun k hk => ?_, fun y hy => ?_⟩
  · have key : ∀ c : U ⧸ TameTaylorWilesSystems.cap U V 1, ((Quotient.out c : U) : H)⁻¹ * k ∈ V ↔ c = QuotientGroup.mk ⟨k, hk⟩ := fun c => by
      rw [← hC ⟨_, mul_mem (inv_mem (Quotient.out c).2) hk⟩]
      conv_rhs => rw [← Quotient.out_eq c]
      rw [show (⟦Quotient.out c⟧ : U ⧸ TameTaylorWilesSystems.cap U V 1) = QuotientGroup.mk (Quotient.out c) from rfl, QuotientGroup.eq]
      exact Iff.rfl
    refine ⟨_, ⟨Finset.mem_image_of_mem _ (Finset.mem_univ (QuotientGroup.mk ⟨k, hk⟩)), (key _).2 rfl⟩, ?_⟩
    rintro y ⟨hy, hyk⟩
    obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 hy
    rw [(key c).1 hyk]
  · obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 hy
    exact (Quotient.out c).2

theorem exists_iwahoriPower_coset_representatives {F : Type} [Field F] [NumberField F] {q : ℕ} (w : Fin q → IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F))
    (m M : ℕ) : ∃ Y : Finset (GQ w m), (∀ k ∈ MaximalCompactAtQ w m, ∃! y, y ∈ Y ∧ y⁻¹ * k ∈ IwahoriPowerSubgroupPi w m M) ∧ ∀ y ∈ Y, y ∈ MaximalCompactAtQ w m :=
  reps _ _ (NormFunctor.AntitoneHeckeRelation.finite_heckeQuotient_of_mem_levels (M := M) (by simp) (by simp) 1)

section cast
variable {A R Γ : Type} [CommRing A] [CommRing R] [Group Γ]
theorem cls_rho {E C' : ModuleCat.{0} A ⥤ Rep.{0} R Γ} {I : Ideal R} (hEF : E = C' ⋙ idealQuotientRepFunctor I) (X : ModuleCat.{0} A)
    (hT : ((C'.obj X).V ⧸ (I • ⊤ : Submodule R (C'.obj X).V)) = (E.obj X).V) (x : (C'.obj X).V) (γ : Γ) :
    (E.obj X).ρ γ (cast hT (Submodule.Quotient.mk x)) = cast hT (Submodule.Quotient.mk ((C'.obj X).ρ γ x)) := by
  subst hEF; rfl
theorem cls_map {E C' : ModuleCat.{0} A ⥤ Rep.{0} R Γ} {I : Ideal R} (hEF : E = C' ⋙ idealQuotientRepFunctor I) {X X' : ModuleCat.{0} A} (φ : X ⟶ X')
    (hT : ((C'.obj X).V ⧸ (I • ⊤ : Submodule R (C'.obj X).V)) = (E.obj X).V)
    (hT' : ((C'.obj X').V ⧸ (I • ⊤ : Submodule R (C'.obj X').V)) = (E.obj X').V) (x : (C'.obj X).V) :
    (E.map φ).hom (cast hT (Submodule.Quotient.mk x)) = cast hT' (Submodule.Quotient.mk ((C'.map φ).hom x)) := by
  subst hEF; rfl
theorem cls_surj {E C' : ModuleCat.{0} A ⥤ Rep.{0} R Γ} {I : Ideal R} (X : ModuleCat.{0} A)
    (hT : ((C'.obj X).V ⧸ (I • ⊤ : Submodule R (C'.obj X).V)) = (E.obj X).V) (y : (E.obj X).V) :
    ∃ x, cast hT (Submodule.Quotient.mk x) = y := by
  obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective _ (cast hT.symm y)
  exact ⟨x, by rw [hx, cast_cast, cast_eq]⟩
end cast

section pk
variable {F : Type} [Field F] [NumberField F] {l q : ℕ} {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData F l q U} {m : ℕ} {ℋ : Type} [Group ℋ]
  {𝒬 : GlobalLevelData Λ m ℋ} {A : Type} [CommRing A] {J : Ideal A} {O : Type} [CommRing O] [Algebra O A] {Γ Z : Type} [Group Γ]
  [MulAction ℋ Z] [MulAction Γ Z] {h : ℕ} {η : Fin h → A} {c : ℕ → PlaceRankIndex q m → Fin h → LaurentRingAtQ O q m}

theorem rho_clsE {𝒞 ℰ : PrimeToPFunctor A Γ U (𝒬.R J)} {M : ℕ → ℕ} {P : ∀ n, PlaceRankIndex q m → 𝒬.R J n} (hE : IsElim 𝒞 ℰ M (𝒬.δ J) P) (n : ℕ)
    (X : ModuleCat.{0} A) (γ : Γ) (x : ((𝒞.F n).obj X).V) :
    ((ℰ.F n).obj X).ρ γ (eliminationClass hE n X x) = eliminationClass hE n X (((𝒞.F n).obj X).ρ γ x) := by
  unfold eliminationClass; exact cls_rho (hE.F n) X _ x γ
theorem map_clsE {𝒞 ℰ : PrimeToPFunctor A Γ U (𝒬.R J)} {M : ℕ → ℕ} {P : ∀ n, PlaceRankIndex q m → 𝒬.R J n} (hE : IsElim 𝒞 ℰ M (𝒬.δ J) P) (n : ℕ)
    {X X' : ModuleCat.{0} A} (φ : X ⟶ X') (x : ((𝒞.F n).obj X).V) :
    ((ℰ.F n).map φ).hom (eliminationClass hE n X x) = eliminationClass hE n X' (((𝒞.F n).map φ).hom x) := by
  unfold eliminationClass; exact cls_map (hE.F n) φ _ _ x
theorem exists_clsE_eq {𝒞 ℰ : PrimeToPFunctor A Γ U (𝒬.R J)} {M : ℕ → ℕ} {P : ∀ n, PlaceRankIndex q m → 𝒬.R J n} (hE : IsElim 𝒞 ℰ M (𝒬.δ J) P) (n : ℕ)
    (X : ModuleCat.{0} A) (y : ((ℰ.F n).obj X).V) : ∃ x, eliminationClass hE n X x = y := by
  unfold eliminationClass; exact cls_surj X _ y

variable (Pk : CochainPackage 𝒬 J Γ Z η c)

theorem g_rep (n : ℕ) (X : ModuleCat.{0} A) (hX : Finite X) (hη : ∀ a (v : X), η a • v = 0) (v : ((Pk.𝒟.F n).obj X).V) :
    ∃ x, Pk.i n X v = ∑ σ, Pk.s n σ X (eliminationClass Pk.hE n X x) ∧ ∀ Y : Finset (GQ (Λ.w n) m),
      (∀ k ∈ MaximalCompactAtQ (Λ.w n) m, ∃! y, y ∈ Y ∧ y⁻¹ * k ∈ IwahoriPowerSubgroupPi (Λ.w n) m (l ^ n)) → (∀ y ∈ Y, y ∈ MaximalCompactAtQ (Λ.w n) m) →
      ∀ z, Pk.g n X v z = ∑ y ∈ Y, Pk.e n X x (((𝒬.D n).j y)⁻¹ • z) := by
  obtain ⟨y, hy⟩ := (Pk.hD.rng n X (Pk.i n X v)).1 ⟨v, rfl⟩
  obtain ⟨x, rfl⟩ := exists_clsE_eq Pk.hE n X y
  exact ⟨x, hy.symm, fun Y h1 h2 => Pk.g_val n X hX hη v x Y h1 h2 hy.symm⟩

theorem g_act [SMulCommClass Γ ℋ Z] (n : ℕ) (X : ModuleCat.{0} A) (hX : Finite X) (hη : ∀ a (v : X), η a • v = 0) (γ : Γ)
    (v : ((Pk.𝒟.F n).obj X).V) (z : Z) : Pk.g n X (((Pk.𝒟.F n).obj X).ρ γ v) z = Pk.g n X v (γ⁻¹ • z) := by
  obtain ⟨Y, hY1, hY2⟩ := exists_iwahoriPower_coset_representatives (Λ.w n) m (l ^ n)
  obtain ⟨x, hx, hg⟩ := g_rep Pk n X hX hη v
  have h2 : Pk.i n X (((Pk.𝒟.F n).obj X).ρ γ v) = ∑ σ, Pk.s n σ X (eliminationClass Pk.hE n X (((Pk.𝒞.F n).obj X).ρ γ x)) := by
    rw [Pk.hD.rho, hx, map_sum]
    exact Finset.sum_congr rfl fun σ _ => by rw [← Pk.hD.s_rho, rho_clsE]
  rw [Pk.g_val n X hX hη _ _ Y hY1 hY2 h2, hg Y hY1 hY2]
  exact Finset.sum_congr rfl fun y _ => by rw [Pk.hC.act, smul_comm]

theorem g_nat (n : ℕ) {X X' : ModuleCat.{0} A} (hX : Finite X) (hη : ∀ a (v : X), η a • v = 0) (hX' : Finite X')
    (hη' : ∀ a (v : X'), η a • v = 0) (φ : X ⟶ X') (v : ((Pk.𝒟.F n).obj X).V) (z : Z) :
    Pk.g n X' (((Pk.𝒟.F n).map φ).hom v) z = ((moduleReductionFunctor _).map φ).hom (Pk.g n X v z) := by
  obtain ⟨Y, hY1, hY2⟩ := exists_iwahoriPower_coset_representatives (Λ.w n) m (l ^ n)
  obtain ⟨x, hx, hg⟩ := g_rep Pk n X hX hη v
  have h2 : Pk.i n X' (((Pk.𝒟.F n).map φ).hom v) = ∑ σ, Pk.s n σ X' (eliminationClass Pk.hE n X' (((Pk.𝒞.F n).map φ).hom x)) := by
    rw [Pk.hD.nat, hx, map_sum]
    exact Finset.sum_congr rfl fun σ _ => by rw [← Pk.hD.s_nat, map_clsE]
  rw [Pk.g_val n X' hX' hη' _ _ Y hY1 hY2 h2, hg Y hY1 hY2, map_sum]
  exact Finset.sum_congr rfl fun y _ => by rw [Pk.hC.nat]
end pk
end IntegralDuality.CosetRepresentativeAction
end
end
section

open ChangeOfWeight CategoryTheory Classicality NumberField
open CharactersWithLocalConditions (Fld)
open ArithmeticGroupCohomology (GLa GLq rationalToAdelicGL₅ localComponentGL prodGL)
open NormFunctor (LvJ levelAwayFromPrime)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace IntegralDuality
namespace GeneralLinearInducedModel

theorem nonempty_YG (L : Fld) [NumberField L] (m : ℕ) (hm : 0 < m) : Nonempty (Classicality.GLLines L m) := by
  refine ⟨Projectivization.mk L (fun _ : Fin m => (1 : L)) fun h => ?_⟩
  have := congrFun h ⟨0, hm⟩
  exact one_ne_zero this

theorem glExt (L : Fld) [NumberField L] (m : ℕ) {g g' : GLa L m} (h : ∀ w, localComponentGL w g = localComponentGL w g') : g = g' := by
  refine Units.ext (Matrix.ext fun i j => AutomorphicRepresentationsGL.ext_ev fun w => ?_)
  have := congrArg (fun x : GL (Fin m) _ => x.val i j) (h w)
  exact this

section
variable {L : Fld} [NumberField L] {m l q h : ℕ} {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData L l q U} {𝒬 : GlobalLevelData Λ m (GLa L m)}
  {O A 𝒢 : Type} [CommRing O] [CommRing A] [Algebra O A] [Group 𝒢] {J : Ideal A} {η : Fin h → A}
  {c : ℕ → PlaceRankIndex q m → Fin h → LaurentRingAtQ O q m} (Pk : CochainPackage 𝒬 J (GLq L m) (AdelicGLBiSet L m) η c)

theorem dIdeal : Pk.𝒟.I = J := Pk.hD.I.trans (Pk.hE.I.trans Pk.hC.I)
theorem dKappa : Pk.𝒟.κ = Λ.κ := Pk.hD.κ.trans (Pk.hE.κ.trans Pk.hC.κ)

theorem alg_eq (n : ℕ) (x : A) : algebraMap A (𝒬.WeylInvariantLevelRing J n) x = Pk.𝒟.s n x := by
  apply Subtype.ext
  have h1 := Pk.hD.hs n x
  rw [Pk.hE.s, Pk.hC.s] at h1
  exact h1.symm

theorem smulAlg {τ : Type} (Q : HeckeMonoidDatum (GLq L m) 𝒢 τ) (a : FiniteCoefficientModule A Q.Δ) (n : ℕ) (x : A) (v : FX Q (Pk.𝒟.F n) a) :
    algebraMap A (𝒬.WeylInvariantLevelRing J n) x • v = fm (Pk.𝒟.F n) (x • LinearMap.id) v := by
  rw [alg_eq Pk n x]
  exact (Pk.𝒟.smul n a.X x v).symm

theorem isInducedAtEachLevel_GL {τ : Type} (Q : HeckeMonoidDatum (GLq L m) 𝒢 τ) (Jl : LvJ L m) (jp : GLa L m →* 𝒢) (hK𝒬 : 𝒬.K = levelAwayFromPrime l Jl)
    (hηJ : ∀ i, η i ∈ J) (hι : Q.ι = jp.comp (rationalToAdelicGL₅ L m)) (hKq : ∀ g, g ∈ prodGL Jl ↔ g ∈ levelAwayFromPrime l Jl ∧ jp g ∈ Q.K)
    (hker : ∀ g, jp g = 1 ↔ ∀ w ∈ UnitaryTraceFormula.ovP L l, localComponentGL w g = 1) (pr : GLa L m →* GLa L m)
    (hpr : ∀ g w, localComponentGL w (pr g) = if w ∈ UnitaryTraceFormula.ovP L l then localComponentGL w g else 1) (sp : 𝒢 →* GLa L m)
    (hsp1 : ∀ y, jp (sp y) = y) (hsp2 : ∀ y, ∀ w ∉ UnitaryTraceFormula.ovP L l, localComponentGL w (sp y) = 1)
    (hsp3 : ∀ y g, jp g = 1 → Commute (sp y) g) :
    InducedFinitenessVanishing.IsInducedAtEachLevel Pk.𝒟 Q (rationalToAdelicGL₅ L m) (prodGL Jl) pr := by
  have : SMulCommClass (GLq L m) (GLa L m) (AdelicGLBiSet L m) := ⟨fun γ k z =>
    show (rationalToAdelicGL₅ L m γ * ((show GLa L m from z) * (MonoidHom.id (GLa L m) k)⁻¹) : GLa L m) =
      rationalToAdelicGL₅ L m γ * (show GLa L m from z) * (MonoidHom.id (GLa L m) k)⁻¹ from (mul_assoc _ _ _).symm⟩
  intro a ha
  have hK0 : ∀ k ∈ prodGL Jl, jp k ∈ Q.K := fun k hk => ((hKq k).1 hk).2
  refine ⟨FunctionModelKernelOperator.kap Q a jp (prodGL Jl) hK0, fun k hk => ?_, fun n hn => ?_⟩
  · have h1 : jp k.1 = 1 := (hker _).2 fun w hw => by
      have := hpr k.1 w
      rw [if_pos hw, hk, map_one] at this
      exact this.symm
    rw [FunctionModelKernelOperator.kap_apply]
    have h2 : (⟨jp k.1, Q.le _ (hK0 _ k.2)⟩ : Q.Δ) = 1 := Subtype.ext h1
    rw [h2, map_one]
  · have hη : ∀ i (v : a.X), η i • v = 0 := fun i v => ha _ (by rw [dIdeal]; exact hηJ i) v
    have hI : (J ^ Λ.κ n • ⊤ : Submodule A a.X) = ⊥ := by
      have := hn.2
      rw [dIdeal, dKappa] at this
      exact this
    have hX : Finite (ModuleCat.of A a.X) := a.fin
    let e0 : FX Q (Pk.𝒟.F n) a →+ (GLa L m → (moduleReductionFunctor (J ^ Λ.κ n)).obj (ModuleCat.of A a.X)) :=
      Pk.g n (ModuleCat.of A a.X)
    have he := QuotientSection.fnId_of_reduction Q (Pk.𝒟.F n) a (rationalToAdelicGL₅ L m) (MonoidHom.id (GLa L m)) 𝒬.K (J ^ Λ.κ n) hI e0
      (Pk.g_inj n _ hX hη).1 (fun f => (Pk.g_inj n _ hX hη).2 f)
      (fun u x z => CosetRepresentativeAction.g_nat Pk n hX hη hX hη (ModuleCat.ofHom u) x z)
      (fun γ x z => CosetRepresentativeAction.g_act Pk n _ hX hη γ x z)
    have hK' : 𝒬.K.map (MonoidHom.id (GLa L m)) = levelAwayFromPrime l Jl := by rw [Subgroup.map_id, hK𝒬]
    have hs : FunctionModelKernelOperator.SecD Q (rationalToAdelicGL₅ L m) (𝒬.K.map (MonoidHom.id (GLa L m))) jp sp := by
      refine ⟨hι, hsp1, fun y => ?_, hsp3⟩
      rw [hK']
      refine Subgroup.mem_iInf.2 fun w => ?_
      show localComponentGL w (sp y) ∈ (if w ∈ UnitaryTraceFormula.ovP L l then ⊤ else Jl w)
      split_ifs with hw
      · trivial
      · rw [hsp2 y w hw]; exact one_mem _
    exact ⟨_, FunctionModelKernelOperator.indM_indRep he hs (smulAlg Pk Q a n) fun g => by rw [hK']; exact hKq g⟩
end
end GeneralLinearInducedModel
end IntegralDuality
end
end
section

open ChangeOfWeight CategoryTheory Classicality
open CharactersWithLocalConditions (Fld)
open ArithmeticGroupCohomology (GLa GLq rationalToAdelicGL₅ localComponentGL prodGL)
open NormFunctor (LvJ levelAwayFromPrime levelArithmeticSubgroup)

set_option linter.unusedVariables false
noncomputable section
namespace IntegralDuality

theorem generalLinearCohomologyBounds_of_indBd_packG (hI : IndBd) (hPk : GLLevelSPartGeometry) : Classicality.T.GeneralLinearCohomologyBounds := by
  intro L _ _ m l q h _ U Λ 𝒬 Jl S ix O A 𝒢 σ _ _ _ _ J η c Pk P jp hm hGLd hGood hAt hη hl
  obtain ⟨pr, hpr, hS, hw, hG⟩ := hPk L m l Jl S hm hGood
  obtain ⟨sp, hsp1, hsp2, -, hsp3⟩ := QuotientSection.secOf (fun w => localComponentGL w) (fun g g' hg => GeneralLinearInducedModel.glExt L m hg)
    (UnitaryTraceFormula.ovP L l) pr hpr jp hAt.sur hAt.ker
  have hY := GeneralLinearInducedModel.nonempty_YG L m hm
  have kB := GeneralLinearInducedModel.isInducedAtEachLevel_GL Pk P.bare Jl jp hGLd.K hη hAt.iot hAt.lev hAt.ker pr hpr sp hsp1 hsp2 hsp3
  have kP := GeneralLinearInducedModel.isInducedAtEachLevel_GL Pk P Jl jp hGLd.K hη hAt.iot hAt.lev hAt.ker pr hpr sp hsp1 hsp2 hsp3
  obtain ⟨h1, h2, h3⟩ := InducedFinitenessVanishing.finAll_ind coef_holds (calc_holds twLaw_holds) hI Pk.𝒟 P (bdG L m)
    (Fintype.card (AutomorphicRepresentationsGL.CP L) * m ^ 2 - 1) (rationalToAdelicGL₅ L m) (prodGL Jl) (levelAwayFromPrime l Jl) (levelArithmeticSubgroup l Jl) pr hS hw hG hY kB
  have h4 := InducedFinitenessVanishing.topN_of_isInducedAtEachLevel hI Pk.𝒟 P (bdG L m) (Fintype.card (AutomorphicRepresentationsGL.CP L) * m ^ 2 - 1) (rationalToAdelicGL₅ L m) (prodGL Jl)
    (levelAwayFromPrime l Jl) (levelArithmeticSubgroup l Jl) pr hS hw hG hY kP
  exact ⟨h1 _ hY, h2, h3, fun Y _ hY' => ⟨h1 Y inferInstance, h4 Y inferInstance⟩⟩
end IntegralDuality

end
end
section

open ChangeOfWeight CategoryTheory Classicality IntegralDuality.RelationQuotientExactness IntegralDuality.QuotientNormIso IntegralDuality.FunctionModelKernelOperator
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace IntegralDuality
namespace QuotientFunctionModel

def rightStabilizer₂ {G X : Type} [Group G] (φ : G → X) : Subgroup G where
  carrier := {k | ∀ z, φ (z * k) = φ z}
  one_mem' := fun z => by rw [mul_one]
  mul_mem' := fun {a b} ha hb z => by rw [← mul_assoc, hb, ha]
  inv_mem' := fun {k} hk z => by rw [← hk (z * k⁻¹), inv_mul_cancel_right]

variable {A R Γ G 𝒢 σ ι : Type} [CommRing A] [CommRing R] [Group Γ] [Group G] [Group 𝒢]
  {P : HeckeMonoidDatum Γ 𝒢 σ} {F : ModuleCat.{0} A ⥤ Rep.{0} R Γ} {a : FiniteCoefficientModule A P.Δ} {ιG : Γ →* G} {K' : Subgroup G}
  {e : FX P F a →+ (G → a.X)} {δ : ι → Rˣ} {Pl y : ι → R} {M : ℕ}

def nmQ (δ : ι → Rˣ) (Pl y : ι → R) (M : ℕ) (V : Type) [AddCommGroup V] [Module R V] (hI : Ids δ Pl y M V)
    (k1 : QuotientFirstExactness δ Pl y M V) (k2 : QuotientSecondExactness δ Pl y M V) (S : Finset ι) : V ⧸ (relationIdealOn δ Pl ↑S • ⊤ : Submodule R V) →ₗ[R] V :=
  (relationIdealOn δ Pl ↑S • ⊤ : Submodule R V).liftQ (nmS δ y M S • LinearMap.id) fun x hx =>
    LinearMap.mem_ker.2 ((normIso hI k1 k2 S).1 x hx)

theorem nmQ_mk (V : Type) [AddCommGroup V] [Module R V] (hI : Ids δ Pl y M V) (k1 : QuotientFirstExactness δ Pl y M V) (k2 : QuotientSecondExactness δ Pl y M V)
    (S : Finset ι) (x : V) : nmQ δ Pl y M V hI k1 k2 S (Submodule.Quotient.mk x) = nmS δ y M S • x := rfl

def eS (e : FX P F a →+ (G → a.X)) (hI : Ids δ Pl y M (FX P F a)) (k1 : QuotientFirstExactness δ Pl y M (FX P F a))
    (k2 : QuotientSecondExactness δ Pl y M (FX P F a)) (S : Finset ι) : FX P (F ⋙ idealQuotientRepFunctor (relationIdealOn δ Pl ↑S)) a →+ (G → a.X) :=
  e.comp (nmQ δ Pl y M (FX P F a) hI k1 k2 S).toAddMonoidHom

variable [Algebra A R]

theorem y_one (hI : Ids δ Pl y M (FX P F a)) (h0 : ∀ l (v : FX P F a), Pl l • v = 0) (l : ι) (v : FX P F a) : y l • v = v := by
  have := (hI l v).1
  rwa [mul_smul, add_smul, one_smul, h0, add_zero] at this

theorem fnIdQuo (he : FnId P F a ιG K' e) (hI : Ids δ Pl y M (FX P F a)) (k1 : QuotientFirstExactness δ Pl y M (FX P F a))
    (k2 : QuotientSecondExactness δ Pl y M (FX P F a)) (h0 : ∀ l (v : FX P F a), Pl l • v = 0) (h : ι → G)
    (hδ : ∀ l x z, e ((δ l : R) • x) z = e x (z * h l)) (S : Finset ι) :
    FnId P (F ⋙ idealQuotientRepFunctor (relationIdealOn δ Pl ↑S)) a ιG (Subgroup.closure ((K' : Set G) ∪ h '' ↑S)) (eS e hI k1 k2 S) := by
  have hw : ∀ l (v : FX P F a), ((δ l : R) * y l) • v = (δ l : R) • v := fun l v => by rw [mul_smul, y_one hI h0]
  have inv : ∀ (u : FX P F a) l, ((δ l : R) * y l) • u = u → ∀ z, e u (z * h l) = e u z := fun u l hu z => by
    rw [← hδ, ← hw, hu]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [injective_iff_map_eq_zero]
    intro x hx
    induction x using Submodule.Quotient.induction_on with
    | H x =>
      have h1 : nmS δ y M S • x = 0 := he.inj (by rw [map_zero]; exact hx)
      exact (Submodule.Quotient.mk_eq_zero _).2 ((normIso hI k1 k2 S).2.1 x h1)
  · intro φ
    constructor
    · rintro ⟨x, rfl⟩
      induction x using Submodule.Quotient.induction_on with
      | H x =>
        intro k hk
        refine (Subgroup.closure_le (rightStabilizer₂ _)).2 ?_ hk
        rintro g (hg | ⟨l, hl, rfl⟩)
        · exact fun z => e_K he _ z g hg
        · exact inv _ l ((normIso hI k1 k2 S).2.2.2 x l hl)
    · intro hφ
      obtain ⟨u, rfl⟩ := (he.rng φ).2 fun k hk => hφ k (Subgroup.subset_closure (Or.inl hk))
      have hu : ∀ l ∈ S, ((δ l : R) * y l) • u = u := fun l hl => he.inj (funext fun z => by
        rw [hw, hδ]; exact hφ _ (Subgroup.subset_closure (Or.inr ⟨l, hl, rfl⟩)) z)
      obtain ⟨x, rfl⟩ := (normIso hI k1 k2 S).2.2.1 u hu
      exact ⟨Submodule.Quotient.mk x, rfl⟩
  · intro u x z
    induction x using Submodule.Quotient.induction_on with
    | H x =>
      show e (nmS δ y M S • fm F u x) z = u (e (nmS δ y M S • x) z)
      rw [← map_smul, he.nat]
  · intro γ x z
    induction x using Submodule.Quotient.induction_on with
    | H x =>
      show e (nmS δ y M S • (F.obj (ModuleCat.of A a.X)).ρ γ x) z = e (nmS δ y M S • x) (ιG γ⁻¹ * z)
      rw [← map_smul, he.act]

end QuotientFunctionModel
end IntegralDuality
end
end
section

open ChangeOfWeight CategoryTheory Classicality NumberField
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions (Fld)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent unitaryProductLevel₂)
open scoped Classical

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace IntegralDuality
namespace UnitaryInducedModel

section
variable [Rank] {L : Fld} [NumberField L] [IsCMField L] {l q h : ℕ} {U : Ultrafilter ℕ} {Λ : AuxiliaryLocalData L l q U}
  {S : Finset (Pl L)} {Jt : AutomorphicCohomology.LocalLevelFamily L} {𝒬 : GlobalLevelData Λ (2 * Rank.r) (hU l S Jt)}
  {O A 𝒢 : Type} [CommRing O] [CommRing A] [Algebra O A] [Group 𝒢] {J : Ideal A} {η : Fin h → A}
  {c : ℕ → PlaceRankIndex q (2 * Rank.r) → Fin h → LaurentRingAtQ O q (2 * Rank.r)} (Pk : CochainPackage 𝒬 J (UUq L) (AdelicUnitaryBiSet (hU l S Jt)) η c)

theorem dIdeal : Pk.𝒟.I = J := Pk.hD.I.trans (Pk.hE.I.trans Pk.hC.I)
theorem dKappa : Pk.𝒟.κ = Λ.κ := Pk.hD.κ.trans (Pk.hE.κ.trans Pk.hC.κ)

theorem alg_eq (n : ℕ) (x : A) : algebraMap A (𝒬.WeylInvariantLevelRing J n) x = Pk.𝒟.s n x := by
  apply Subtype.ext
  have h1 := Pk.hD.hs n x
  rw [Pk.hE.s, Pk.hC.s] at h1
  exact h1.symm

theorem smulAlg {τ : Type} (Q : HeckeMonoidDatum (UUq L) 𝒢 τ) (a : FiniteCoefficientModule A Q.Δ) (n : ℕ) (x : A) (v : FX Q (Pk.𝒟.F n) a) :
    algebraMap A (𝒬.WeylInvariantLevelRing J n) x • v = fm (Pk.𝒟.F n) (x • LinearMap.id) v := by
  rw [alg_eq Pk n x]
  exact (Pk.𝒟.smul n a.X x v).symm

theorem induced_cohomology_unitary_level {τ : Type} {ix : ∀ n, 𝒬.I n → Pl L × ℕ} (Q : HeckeMonoidDatum (UUq L) 𝒢 τ) (jp : UUa L →* 𝒢) (hd : UnitaryGlobalData 𝒬 ix)
    (hηJ : ∀ i, η i ∈ J) (hι : Q.ι = jp.comp (rationalToAdelicUnitary₂ L)) (hKq : ∀ g, g ∈ unitaryProductLevel₂ Jt ↔ g ∈ levelFullAtPrime l Jt ∧ jp g ∈ Q.K)
    (hker : ∀ g, jp g = 1 ↔ ∀ w ∈ UnitaryTraceFormula.ovP L l, unitaryLocalComponent w g = 1) (pr : UUa L →* UUa L)
    (hpr : ∀ g w, unitaryLocalComponent w (pr g) = if w ∈ UnitaryTraceFormula.ovP L l then unitaryLocalComponent w g else 1) (sp : 𝒢 →* UUa L)
    (hsp1 : ∀ y, jp (sp y) = y) (hsp2 : ∀ y, ∀ w ∉ UnitaryTraceFormula.ovP L l, unitaryLocalComponent w (sp y) = 1)
    (hsp3 : ∀ y g, jp g = 1 → Commute (sp y) g) :
    InducedFinitenessVanishing.IsInducedAtEachLevel Pk.𝒟 Q (rationalToAdelicUnitary₂ L) (unitaryProductLevel₂ Jt) pr := by
  have : SMulCommClass (UUq L) (hU l S Jt) (AdelicUnitaryBiSet (hU l S Jt)) := ⟨fun γ k z =>
    show (rationalToAdelicUnitary₂ L γ * ((show UUa L from z) * ((hU l S Jt).subtype k)⁻¹) : UUa L) =
      rationalToAdelicUnitary₂ L γ * (show UUa L from z) * ((hU l S Jt).subtype k)⁻¹ from (mul_assoc _ _ _).symm⟩
  intro a ha
  have hK0 : ∀ k ∈ unitaryProductLevel₂ Jt, jp k ∈ Q.K := fun k hk => ((hKq k).1 hk).2
  refine ⟨FunctionModelKernelOperator.kap Q a jp (unitaryProductLevel₂ Jt) hK0, fun k hk => ?_, fun n hn => ?_⟩
  · have h1 : jp k.1 = 1 := (hker _).2 fun w hw => by
      have := hpr k.1 w
      rw [if_pos hw, hk, map_one] at this
      exact this.symm
    rw [FunctionModelKernelOperator.kap_apply]
    have h2 : (⟨jp k.1, Q.le _ (hK0 _ k.2)⟩ : Q.Δ) = 1 := Subtype.ext h1
    rw [h2, map_one]
  · have hη : ∀ i (v : a.X), η i • v = 0 := fun i v => ha _ (by rw [dIdeal]; exact hηJ i) v
    have hI : (J ^ Λ.κ n • ⊤ : Submodule A a.X) = ⊥ := by
      have := hn.2
      rw [dIdeal, dKappa] at this
      exact this
    have hX : Finite (ModuleCat.of A a.X) := a.fin
    let e0 : FX Q (Pk.𝒟.F n) a →+ (UUa L → (moduleReductionFunctor (J ^ Λ.κ n)).obj (ModuleCat.of A a.X)) :=
      Pk.g n (ModuleCat.of A a.X)
    have he := QuotientSection.fnId_of_reduction Q (Pk.𝒟.F n) a (rationalToAdelicUnitary₂ L) (hU l S Jt).subtype 𝒬.K (J ^ Λ.κ n) hI e0
      (Pk.g_inj n _ hX hη).1 (fun f => (Pk.g_inj n _ hX hη).2 f)
      (fun u x z => CosetRepresentativeAction.g_nat Pk n hX hη hX hη (ModuleCat.ofHom u) x z)
      (fun γ x z => CosetRepresentativeAction.g_act Pk n _ hX hη γ x z)
    have hmem : ∀ g, g ∈ 𝒬.K.map (hU l S Jt).subtype ↔ g ∈ levelFullAtPrime l Jt ∧ g ∈ hU l S Jt := fun g => by
      rw [hd.K, Subgroup.subgroupOf_map_subtype, Subgroup.mem_inf]
    have hs : FunctionModelKernelOperator.SecD Q (rationalToAdelicUnitary₂ L) (𝒬.K.map (hU l S Jt).subtype) jp sp := by
      refine ⟨hι, hsp1, fun y => (hmem _).2 ⟨?_, ?_⟩, hsp3⟩
      · unfold levelFullAtPrime; rw [UnitaryLevelSectionAtL.mem_prod]; intro w
        split_ifs with hw
        · trivial
        · rw [hsp2 y w hw]; exact one_mem _
      · unfold hU; rw [UnitaryLevelSectionAtL.mem_prod]; intro w
        split_ifs with hw
        · rw [hsp2 y w hw.2]; exact one_mem _
        · trivial
    exact ⟨_, FunctionModelKernelOperator.indM_indRep he hs (smulAlg Pk Q a n) fun g => by
      rw [hmem, hKq]
      exact ⟨fun ⟨h1, h2⟩ => ⟨⟨h1, UnitaryLevelSectionAtL.mem_hU_of_mem_prodUU ((hKq g).2 ⟨h1, h2⟩)⟩, h2⟩, fun h => ⟨h.1.1, h.2⟩⟩⟩
end
end UnitaryInducedModel
end IntegralDuality
end
end
