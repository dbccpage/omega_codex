import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.CochainTowers.ChainMapsAndCones
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.CochainTowers.CoefficientBaseChange
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.Towers.AdditiveEquivalences
import Gln.Reciprocity.RegularWeight.Families.UnitTorsion.KillingCohomology
import Gln.Reciprocity.RegularWeight.AutomorphicForms.SiegelParabolic.FunctionSpaces
section

open ChangeOfWeight Filter CategoryTheory
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace DevissageFirstClause
open IdealPowerExactSequence BoundsForIdealPowers

theorem qKilled {A Δ : Type} [CommRing A] [Monoid Δ] (J : Ideal A) (N : ProfiniteCoefficientModule A Δ) (i : ℕ)
    (h : ∀ x ∈ J, ∀ v : N.X, x • v ∈ N.F i) : (J • ⊤ : Submodule A (N.q i).X) = ⊥ := by
  refine eq_bot_iff.mpr (Submodule.smul_le.mpr fun r hr v _ => ?_)
  induction v using Submodule.Quotient.induction_on with
  | H w =>
    show r • (Submodule.Quotient.mk w : N.X ⧸ N.F i) ∈ (⊥ : Submodule A (N.X ⧸ N.F i))
    rw [← Submodule.Quotient.mk_smul, Submodule.mem_bot, Submodule.Quotient.mk_eq_zero]
    exact h r hr w

section
variable {A Γ 𝒢 σ Y : Type} [CommRing A] [Group Γ] [Group 𝒢] [MulAction Γ Y] {U : Ultrafilter ℕ} {R : ℕ → Type}
  [∀ n, CommRing (R n)]

theorem clauseOne (hC : T.Coef) (hK : T.Calc) (𝒳 : PrimeToPFunctor A Γ U R) (P : HeckeMonoidDatum Γ 𝒢 σ) (𝒜 ℬ : IntegralDuality.InvariantDownwardFamily Γ Y) (D : ℕ)
    (H : ∀ M : FiniteCoefficientModule A P.bare.Δ, (𝒳.I • ⊤ : Submodule A M.X) = ⊥ → ∀ j, (∃ c : ℕ, ∀ᶠ n in (U : Filter ℕ),
      Finite (ComplexCohomology (cyC 𝒜 ℬ (indRep P.bare (𝒳.F n) M)) j) ∧ Nat.card (ComplexCohomology (cyC 𝒜 ℬ (indRep P.bare (𝒳.F n) M)) j) ≤ c) ∧
      (D < j → ∀ᶠ n in (U : Filter ℕ), Subsingleton (ComplexCohomology (cyC 𝒜 ℬ (indRep P.bare (𝒳.F n) M)) j))) :
    FinAll 𝒳 P 𝒜 ℬ D := by
  have hb : ∀ N : ProfiniteCoefficientModule A P.bare.Δ, (∀ x ∈ 𝒳.I, ∀ (v : N.X) i, x • v ∈ N.F i) → TowerBoundedVanishing 𝒳 P 𝒜 ℬ D N := fun N hN =>
    ⟨fun i j => (H (N.q i) (qKilled 𝒳.I N i fun x hx v => hN x hx v i) j).1,
     fun i j hj => (H (N.q i) (qKilled 𝒳.I N i fun x hx v => hN x hx v i) j).2 hj⟩
  intro M hM
  refine ⟨fun i j => ?_, fun i j hj => ?_⟩
  · obtain ⟨k, hk⟩ := hM i
    exact (bound_of_ideal_pow_kills hC hK 𝒳 P 𝒜 ℬ D hb k (constFiltration M i) fun x hx v _ => hk x hx v).1 0 j
  · obtain ⟨k, hk⟩ := hM i
    exact (bound_of_ideal_pow_kills hC hK 𝒳 P 𝒜 ℬ D hb k (constFiltration M i) fun x hx v _ => hk x hx v).2 0 j hj
end
end DevissageFirstClause
end Classicality
end
end
section

open ChangeOfWeight CategoryTheory MvPolynomial

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace InducedCochainAdditiveMaps
section
variable {A A' Γ 𝒢 σ : Type} [CommRing A] [CommRing A'] [Group Γ] [Group 𝒢] {R R' : Type} [CommRing R] [CommRing R']
  (P : HeckeMonoidDatum Γ 𝒢 σ) {F : ModuleCat.{0} A ⥤ Rep.{0} R Γ} {F' : ModuleCat.{0} A' ⥤ Rep.{0} R' Γ} {M : FiniteCoefficientModule A P.Δ} {M' : FiniteCoefficientModule A' P.Δ}

def inducedAddHom₂ (φ : FX P F M →+ FX P F' M') (hδ : ∀ (δ : P.Δ) v, φ (fm F (M.act δ) v) = fm F' (M'.act δ) (φ v)) :
    IndS P F M →+ IndS P F' M' where
  toFun f := ⟨fun g => φ (f.1 g), fun k hk g => by
    show fm F' (M'.act ⟨k, P.le k hk⟩) (φ (f.1 (g * k))) = φ (f.1 g)
    rw [← hδ, f.2 k hk g]⟩
  map_zero' := Subtype.ext (funext fun g => map_zero φ)
  map_add' f f' := Subtype.ext (funext fun g => map_add φ _ _)

variable {P}
theorem inducedAddHom_apply (φ : FX P F M →+ FX P F' M') (hδ) (f : IndS P F M) (g : 𝒢) : (inducedAddHom₂ P φ hδ f).1 g = φ (f.1 g) := rfl

theorem inducedAddHom_indU (φ : FX P F M →+ FX P F' M') (hδ : ∀ (δ : P.Δ) v, φ (fm F (M.act δ) v) = fm F' (M'.act δ) (φ v)) (a : σ)
    (f : IndS P F M) : inducedAddHom₂ P φ hδ (indU P F M a f) = indU P F' M' a (inducedAddHom₂ P φ hδ f) :=
  Subtype.ext (funext fun g => by
    show φ (∑ x ∈ P.rep a, fm F (M.act x) (f.1 (g * x))) = ∑ x ∈ P.rep a, fm F' (M'.act x) (φ (f.1 (g * x)))
    rw [map_sum]
    exact Finset.sum_congr rfl fun x _ => hδ x _)

theorem inducedAddHom_indA (φ : FX P F M →+ FX P F' M') (hδ : ∀ (δ : P.Δ) v, φ (fm F (M.act δ) v) = fm F' (M'.act δ) (φ v))
    (ρ : R →+* R') (hs : ∀ (c : R) v, φ (c • v) = ρ c • φ v) (c : MvPolynomial σ R) (f : IndS P F M) :
    inducedAddHom₂ P φ hδ (indA P F M c f) = indA P F' M' (MvPolynomial.map ρ c) (inducedAddHom₂ P φ hδ f) := by
  induction c using MvPolynomial.induction_on generalizing f with
  | C r =>
    rw [MvPolynomial.map_C, show (C r : MvPolynomial σ R) = algebraMap R _ r from rfl,
      show (C (ρ r) : MvPolynomial σ R') = algebraMap R' _ (ρ r) from rfl, AlgHom.commutes, AlgHom.commutes,
      Module.algebraMap_end_apply, Module.algebraMap_end_apply]
    exact Subtype.ext (funext fun g => hs r (f.1 g))
  | add p q hp hq =>
    rw [map_add, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, map_add, hp, hq]
  | mul_X p a hp =>
    rw [map_mul, map_mul, MvPolynomial.map_X, map_mul, Module.End.mul_apply, Module.End.mul_apply, indA_X, indA_X, hp, inducedAddHom_indU]

theorem inducedAddHom_indG (φ : FX P F M →+ FX P F' M') (hδ : ∀ (δ : P.Δ) v, φ (fm F (M.act δ) v) = fm F' (M'.act δ) (φ v))
    (hρ : ∀ γ v, φ ((F.obj (ModuleCat.of A M.X)).ρ γ v) = (F'.obj (ModuleCat.of A' M'.X)).ρ γ (φ v)) (γ : Γ) (f : IndS P F M) :
    inducedAddHom₂ P φ hδ (inducedLeftTranslation P F M γ f) = inducedLeftTranslation P F' M' γ (inducedAddHom₂ P φ hδ f) :=
  Subtype.ext (funext fun g => hρ γ _)
end

section
variable {A A' Γ 𝒢 σ : Type} [CommRing A] [CommRing A'] [Group Γ] [Group 𝒢] {R R' : Type} [CommRing R] [CommRing R']
  {P : HeckeMonoidDatum Γ 𝒢 σ} {F : ModuleCat.{0} A ⥤ Rep.{0} R Γ} {F' : ModuleCat.{0} A' ⥤ Rep.{0} R' Γ} {M : FiniteCoefficientModule A P.Δ} {M' : FiniteCoefficientModule A' P.Δ}
theorem inducedAddHom_indA_map (ψ : FX P F' M' →+ FX P F M) (hδ : ∀ (δ : P.Δ) v, ψ (fm F' (M'.act δ) v) = fm F (M.act δ) (ψ v))
    (ρ : R →+* R') (hs : ∀ (c : R) v, ψ (ρ c • v) = c • ψ v) (c : MvPolynomial σ R) (f : IndS P F' M') :
    inducedAddHom₂ P ψ hδ (indA P F' M' (MvPolynomial.map ρ c) f) = indA P F M c (inducedAddHom₂ P ψ hδ f) := by
  induction c using MvPolynomial.induction_on generalizing f with
  | C r =>
    rw [MvPolynomial.map_C, show (C r : MvPolynomial σ R) = algebraMap R _ r from rfl,
      show (C (ρ r) : MvPolynomial σ R') = algebraMap R' _ (ρ r) from rfl, AlgHom.commutes, AlgHom.commutes,
      Module.algebraMap_end_apply, Module.algebraMap_end_apply]
    exact Subtype.ext (funext fun g => hs r (f.1 g))
  | add p q hp hq =>
    rw [map_add, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, map_add, hp, hq]
  | mul_X p a hp =>
    rw [map_mul, map_mul, MvPolynomial.map_X, map_mul, Module.End.mul_apply, Module.End.mul_apply, indA_X, indA_X, hp, inducedAddHom_indU]
end

section
variable {T T' Γ Y : Type} [CommRing T] [CommRing T'] [Group Γ] [MulAction Γ Y]
  {N : Rep.{0} T Γ} {N' : Rep.{0} T' Γ} (e : N.V →+ N'.V) (hρ : ∀ γ v, e (N.ρ γ v) = N'.ρ γ (e v))
def cochainAddHom (𝒜 ℬ : IntegralDuality.InvariantDownwardFamily Γ Y) (n : ℕ) : IntegralDuality.coch 𝒜 ℬ N n →+ IntegralDuality.coch 𝒜 ℬ N' n where
  toFun f := ⟨fun y => e (f.1 y), fun γ y => by show e (f.1 (γ • y)) = _; rw [f.2.1 γ y, hρ],
    fun y h => by show e (f.1 y) = 0; rw [f.2.2 y h, map_zero]⟩
  map_zero' := Subtype.ext (funext fun y => map_zero e)
  map_add' f g := Subtype.ext (funext fun y => map_add e _ _)

theorem cochainAddHom_apply (𝒜 ℬ : IntegralDuality.InvariantDownwardFamily Γ Y) (n : ℕ) (f : IntegralDuality.coch 𝒜 ℬ N n) (y) : (cochainAddHom e hρ 𝒜 ℬ n f).1 y = e (f.1 y) := rfl

theorem dA (𝒜 ℬ : IntegralDuality.InvariantDownwardFamily Γ Y) (j : ℕ) (v : IntegralDuality.coch 𝒜 ℬ N j) :
    cochainAddHom e hρ 𝒜 ℬ (j + 1) (IntegralDuality.dCo 𝒜 ℬ N j v) = IntegralDuality.dCo 𝒜 ℬ N' j (cochainAddHom e hρ 𝒜 ℬ j v) :=
  Subtype.ext (funext fun y => by
    show e ((IntegralDuality.dCo 𝒜 ℬ N j v).1 y) = (IntegralDuality.dCo 𝒜 ℬ N' j (cochainAddHom e hρ 𝒜 ℬ j v)).1 y
    rw [IntegralDuality.dCo_val, IntegralDuality.dCo_val]
    split_ifs
    · simp only [IntegralDuality.alternatingFaceSum, map_sum, map_zsmul]; rfl
    · exact map_zero e)
end
end InducedCochainAdditiveMaps
end Classicality
end
end
section

open ChangeOfWeight Filter CategoryTheory MvPolynomial
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace TowerIsoLift
open CoeffBaseChangeDefs LevelwiseBaseChange InducedCochainAdditiveMaps
section
variable {A A' Γ 𝒢 σ Y : Type} [CommRing A] [CommRing A'] [Group Γ] [Group 𝒢] [MulAction Γ Y] {U : Ultrafilter ℕ}
  {R R' : ℕ → Type} [∀ n, CommRing (R n)] [∀ n, CommRing (R' n)] {𝒳 : PrimeToPFunctor A Γ U R} {𝒳' : PrimeToPFunctor A' Γ U R'}
  {ρ : ∀ n, R n →+* R' n} {P : HeckeMonoidDatum Γ 𝒢 σ} {M : ProfiniteCoefficientModule A P.Δ} {M' : ProfiniteCoefficientModule A' P.Δ}

def iF (L : LevelwiseSemilinearMaps 𝒳 𝒳' ρ P M M') (n i : ℕ) : (indRep P (𝒳.F n) (M.q i)).V →+ (indRep P (𝒳'.F n) (M'.q i)).V :=
  inducedAddHom₂ P (L.φ n i) (L.φδ n i)
def iG (L : LevelwiseSemilinearMaps 𝒳 𝒳' ρ P M M') (n i : ℕ) : (indRep P (𝒳'.F n) (M'.q i)).V →+ (indRep P (𝒳.F n) (M.q i)).V :=
  inducedAddHom₂ P (L.ψ n i) (L.ψδ n i)

theorem iF_comm_rho (L : LevelwiseSemilinearMaps 𝒳 𝒳' ρ P M M') (n i : ℕ) (γ : Γ) (v) :
    iF L n i ((indRep P (𝒳.F n) (M.q i)).ρ γ v) = (indRep P (𝒳'.F n) (M'.q i)).ρ γ (iF L n i v) :=
  inducedAddHom_indG _ _ (L.φρ n i) γ v
theorem iG_rho_comm (L : LevelwiseSemilinearMaps 𝒳 𝒳' ρ P M M') (n i : ℕ) (γ : Γ) (v) :
    iG L n i ((indRep P (𝒳'.F n) (M'.q i)).ρ γ v) = (indRep P (𝒳.F n) (M.q i)).ρ γ (iG L n i v) :=
  inducedAddHom_indG _ _ (L.ψρ n i) γ v
theorem iF_smul (L : LevelwiseSemilinearMaps 𝒳 𝒳' ρ P M M') (n i : ℕ) (c : MvPolynomial σ (R n)) (v : (indRep P (𝒳.F n) (M.q i)).V) :
    iF L n i (c • v) = MvPolynomial.map (ρ n) c • iF L n i v :=
  inducedAddHom_indA _ _ (ρ n) (L.φs n i) c v
theorem iG_map_smul (L : LevelwiseSemilinearMaps 𝒳 𝒳' ρ P M M') (n i : ℕ) (c : MvPolynomial σ (R n)) (v : (indRep P (𝒳'.F n) (M'.q i)).V) :
    iG L n i (MvPolynomial.map (ρ n) c • v) = c • iG L n i v :=
  inducedAddHom_indA_map _ _ (ρ n) (L.ψs n i) c v

def evIsoOf (𝒜 ℬ : IntegralDuality.InvariantDownwardFamily Γ Y) (L : LevelwiseSemilinearMaps 𝒳 𝒳' ρ P M M') :
    EvIso U (fun n => MvPolynomial.map (ρ n)) (𝒳.cy P 𝒜 ℬ M) (𝒳'.cy P 𝒜 ℬ M') where
  F n i j := cochainAddHom (iF L n i) (iF_comm_rho L n i) 𝒜.fr ℬ.fr j
  G n i j := cochainAddHom (iG L n i) (iG_rho_comm L n i) 𝒜.fr ℬ.fr j
  dF n i j v := dA _ _ 𝒜.fr ℬ.fr j v
  dG n i j v := dA _ _ 𝒜.fr ℬ.fr j v
  sF n i j c v := Subtype.ext (funext fun y => iF_smul L n i c (v.1 y))
  sG n i j c v := Subtype.ext (funext fun y => iG_map_smul L n i c (v.1 y))
  inv i := by
    filter_upwards [L.inv i] with n h
    intro j
    exact ⟨fun v => Subtype.ext (funext fun y => Subtype.ext (funext fun g => h.1 _)),
      fun v => Subtype.ext (funext fun y => Subtype.ext (funext fun g => h.2 _))⟩
  tF i i' h := by
    filter_upwards [L.tr i i' h] with n hn
    intro j v
    refine Subtype.ext (funext fun y => ?_)
    show iF L n i (if 𝒜.fr.mem (Set.range y) then (indMap P (𝒳.F n) (quotientTransition M h)).hom (v.1 y) else 0) =
      if 𝒜.fr.mem (Set.range y) then (indMap P (𝒳'.F n) (quotientTransition M' h)).hom (iF L n i' (v.1 y)) else 0
    split_ifs
    · exact Subtype.ext (funext fun g => hn _)
    · exact map_zero _
end

theorem twLift : TwLift := fun A A' Γ 𝒢 σ Y _ _ _ _ _ U R R' _ _ 𝒳 𝒳' ρ P 𝒜 ℬ M M' L => ⟨evIsoOf 𝒜 ℬ L⟩
end TowerIsoLift
end Classicality
end
end
section

set_option linter.unusedVariables false
namespace Classicality
namespace BaseChangeOfTowerIso
theorem baseCh_of_baseChangeTowerIso (h : CoeffBaseChangeDefs.BaseChangeTowerIso) : T.BaseCh := baseCh_red h UltraproductTowerIso.twIsoK
end BaseChangeOfTowerIso
theorem baseChange_of_levelwise_maps (h : LevelwiseBaseChange.BaseChangeLevelwiseMaps) : T.BaseCh := BaseChangeOfTowerIso.baseCh_of_baseChangeTowerIso (LevelwiseBaseChange.asm TowerIsoLift.twLift h)
end Classicality

end
section

open ChangeOfWeight ChangeOfWeight.CochainCone Filter

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace KoszulNakayamaNullhomotopy
open CohomologyKillingQuotient
section
variable {T : Type} [CommRing T]
def IsNullHomotopicSmul (C : NonnegCochainComplex T) (x : T) : Prop := ∃ h : ∀ j, C.X j →ₗ[T] C.shX j,
  ∀ j a, toX C j (h (j + 1) (C.d j a)) - shiftedDifferential C j (h j a) = x • a
def nullHomotopicIdeal (C : NonnegCochainComplex T) : Ideal T where
  carrier := {x | IsNullHomotopicSmul C x}
  zero_mem' := ⟨fun _ => 0, fun j a => by
    show (0 : C.X j) - shiftedDifferential C j 0 = _
    simp⟩
  add_mem' := by
    rintro x y ⟨h, hh⟩ ⟨g, hg⟩
    refine ⟨fun j => h j + g j, fun j a => ?_⟩
    show toX C j (h (j + 1) (C.d j a)) + toX C j (g (j + 1) (C.d j a)) - shiftedDifferential C j (h j a + g j a) = _
    rw [map_add, add_smul, ← hh, ← hg]; abel
  smul_mem' := by
    rintro c x ⟨h, hh⟩
    refine ⟨fun j => c • h j, fun j a => ?_⟩
    show c • toX C j (h (j + 1) (C.d j a)) - shiftedDifferential C j (c • h j a) = _
    rw [map_smul, smul_eq_mul, mul_smul, ← hh, smul_sub]
def coneHomotopicMulMap (C : NonnegCochainComplex T) (r r' : T) (h : ∀ j, C.X j →ₗ[T] C.shX j)
    (hh : ∀ j a, toX C j (h (j + 1) (C.d j a)) - shiftedDifferential C j (h j a) = (r' - r) • a) :
    NonnegCochainMap (C.cone (mulC C r)) (C.cone (mulC C r')) where
  f j := LinearMap.prod (LinearMap.fst T _ _) (LinearMap.snd T (C.X j) (C.shX j) + h j ∘ₗ LinearMap.fst T (C.X j) (C.shX j))
  comm j := by
    rintro ⟨a, c⟩
    refine Prod.ext rfl ?_
    show (r • a + shiftedDifferential C j c) + toX C j (h (j + 1) (C.d j a)) = r' • a + shiftedDifferential C j (c + h j a)
    rw [map_add, eq_add_of_sub_eq (hh j a), sub_smul]; abel
theorem kills_cone_of_nullHomotopic_sub (C : NonnegCochainComplex T) (r r' : T) (hn : IsNullHomotopicSmul C (r' - r)) {j : ℕ} {b : T} (hk : SendsCocyclesToCoboundaries (C.cone (mulC C r')) j b) :
    SendsCocyclesToCoboundaries (C.cone (mulC C r)) j b := by
  obtain ⟨h, hh⟩ := hn
  refine SendsCocyclesToCoboundaries.retract (coneHomotopicMulMap C r r' h hh) (coneHomotopicMulMap C r' r (fun j => -h j) fun j a => ?_) (fun j v => ?_) hk
  · show -toX C j (h (j + 1) (C.d j a)) - shiftedDifferential C j (-h j a) = _
    rw [map_neg, ← neg_sub r' r, neg_smul, ← hh]; abel
  · obtain ⟨a, c⟩ := v
    refine Prod.ext rfl ?_
    show c + h j a + -h j a = c
    abel
theorem isNullHomotopicSmul_cone_self (C : NonnegCochainComplex T) (x : T) : IsNullHomotopicSmul (C.cone (mulC C x)) x := by
  refine ⟨fun j => match j with
    | 0 => 0
    | k + 1 => LinearMap.inl T (C.X k) (C.shX k) ∘ₗ LinearMap.snd T (C.X (k + 1)) (C.X k), fun j v => ?_⟩
  obtain ⟨a, c⟩ := v
  cases j with
  | zero =>
    refine Prod.ext ?_ rfl
    show (x • a + 0) - 0 = x • a
    simp
  | succ k =>
    refine Prod.ext ?_ ?_
    · show (x • a + -C.d k (toX C k c)) - -C.d k (toX C k c) = x • a
      abel
    · show (0 : C.X k) - -(x • toX C k c + shiftedDifferential C k 0) = x • toX C k c
      rw [map_zero]; abel
theorem isNullHomotopicSmul_cone (C : NonnegCochainComplex T) (θ x : T) (hn : IsNullHomotopicSmul C x) : IsNullHomotopicSmul (C.cone (mulC C θ)) x := by
  obtain ⟨h, hh⟩ := hn
  refine ⟨fun j => match j with
    | 0 => 0
    | k + 1 => LinearMap.prodMap (h (k + 1) : C.X (k + 1) →ₗ[T] C.X k) (-h k), fun j v => ?_⟩
  obtain ⟨a, c⟩ := v
  cases j with
  | zero =>
    refine Prod.ext ?_ rfl
    exact hh 0 a
  | succ k =>
    refine Prod.ext (hh (k + 1) a) ?_
    have e1 : toX C k (h (k + 1) (θ • a + -C.d k (toX C k c))) =
        θ • toX C k (h (k + 1) a) + -toX C k (h (k + 1) (C.d k (toX C k c))) := by rw [map_add, map_smul, map_neg]; rfl
    show -toX C k (h (k + 1) (θ • a + -C.d k (toX C k c))) - -(θ • toX C k (h (k + 1) a) + shiftedDifferential C k (-h k (toX C k c))) =
      x • toX C k c
    rw [e1, map_neg, ← hh]; abel
def iteratedCone (C : NonnegCochainComplex T) : List T → NonnegCochainComplex T
  | [] => C
  | θ :: l => (iteratedCone C l).cone (mulC _ θ)
def iteratedConeMap {C C' : NonnegCochainComplex T} (f : NonnegCochainMap C C') : ∀ l, NonnegCochainMap (iteratedCone C l) (iteratedCone C' l)
  | [] => f
  | θ :: l => NonnegCochainMap.coneMap (iteratedConeMap f l) fun j v => by simp [mulC]
theorem isNullHomotopicSmul_iteratedCone (C : NonnegCochainComplex T) (l : List T) (x : T) (hx : x ∈ l) : IsNullHomotopicSmul (iteratedCone C l) x := by
  induction l with
  | nil => cases hx
  | cons θ l ih =>
    rcases List.mem_cons.1 hx with rfl | h
    · exact isNullHomotopicSmul_cone_self _ _
    · exact isNullHomotopicSmul_cone _ _ _ (ih h)
theorem gd_prodMap {Y E Y' E' : Type} [AddCommGroup Y] [Module T Y] [AddCommGroup E] [Module T E] [AddCommGroup Y'] [Module T Y']
    [AddCommGroup E'] [Module T E'] {π : Y →ₗ[T] E} {π' : Y' →ₗ[T] E'} {r N : T} (h : Gd π r N) (h' : Gd π' r N) :
    Gd (π.prodMap π') r N where
  sur := h.sur.prodMap h'.sur
  ker v hv := by
    obtain ⟨w, hw⟩ := h.ker v.1 (congrArg Prod.fst hv)
    obtain ⟨w', hw'⟩ := h'.ker v.2 (congrArg Prod.snd hv)
    exact ⟨(w, w'), Prod.ext hw hw'⟩
  pz v := Prod.ext (h.pz v.1) (h'.pz v.2)
  kr v hv := by
    obtain ⟨w, hw⟩ := h.kr v.1 (congrArg Prod.fst hv)
    obtain ⟨w', hw'⟩ := h'.kr v.2 (congrArg Prod.snd hv)
    exact ⟨(w, w'), Prod.ext hw hw'⟩
  kn v hv := by
    obtain ⟨w, hw⟩ := h.kn v.1 (congrArg Prod.fst hv)
    obtain ⟨w', hw'⟩ := h'.kn v.2 (congrArg Prod.snd hv)
    exact ⟨(w, w'), Prod.ext hw hw'⟩
  zz v := Prod.ext (h.zz v.1) (h'.zz v.2)
theorem gd_iteratedConeMap {Y E : NonnegCochainComplex T} {π : NonnegCochainMap Y E} {r N : T} (hg : ∀ j, Gd (π.f j) r N) (l : List T) :
    ∀ j, Gd ((iteratedConeMap π l).f j) r N := by
  induction l with
  | nil => exact hg
  | cons θ l ih =>
    intro j
    refine gd_prodMap (π' := (iteratedConeMap π l).shF j) (ih j) ?_
    cases j with
    | zero => exact ⟨fun _ => ⟨0, rfl⟩, fun _ _ => ⟨0, rfl⟩, fun _ => rfl, fun _ _ => ⟨0, rfl⟩, fun _ _ => ⟨0, rfl⟩, fun _ => rfl⟩
    | succ k => exact ih k
theorem step {Y E E' : NonnegCochainComplex T} {π : NonnegCochainMap Y E} {π' : NonnegCochainMap Y E'} {r N r' N' : T} (hg : ∀ j, Gd (π.f j) r N)
    (hg' : ∀ j, Gd (π'.f j) r' N') (l : List T) (hr : r' - r ∈ Ideal.span {x | x ∈ l}) (D : ℕ) (b : T)
    (h : ∀ j ≤ D, SendsCocyclesToCoboundaries (iteratedCone E' l) j b) : ∀ j ≤ D, SendsCocyclesToCoboundaries (iteratedCone E l) j (b ^ (2 * (D + 1))) := fun j hj => by
  have hn : IsNullHomotopicSmul (iteratedCone Y l) (r' - r) := (Ideal.span_le (I := nullHomotopicIdeal (iteratedCone Y l))).2 (fun x hx => isNullHomotopicSmul_iteratedCone Y l x hx) hr
  have := cone_quo (gd_iteratedConeMap hg l) (b * b) j fun k hk =>
    kills_cone_of_nullHomotopic_sub _ r r' hn (quo_cone (gd_iteratedConeMap hg' l) k b fun m hm => h m (by omega))
  rw [← pow_two, ← pow_mul] at this
  exact this.pow (by omega)
theorem kos_top (C : NonnegCochainComplex T) (l : List T) (j : ℕ) (h : ∀ k ≤ j, j ≤ k + l.length → SendsCocyclesToCoboundaries C k 1) : SendsCocyclesToCoboundaries (iteratedCone C l) j 1 := by
  induction l generalizing j with
  | nil => exact h j le_rfl (by simp)
  | cons θ l ih =>
    have := cone_sendsCocyclesToCoboundaries_mul (iteratedCone C l) θ j 1 1 (ih j fun k hk hk' => h k hk (by rw [List.length_cons]; omega))
      fun k e => ih k fun m hm hm' => h m (by omega) (by rw [List.length_cons]; omega)
    rwa [mul_one] at this
end

section
variable {R : ℕ → Type} [∀ n, CommRing (R n)] {U : Ultrafilter ℕ}
theorem kos_X (T : ComplexTower₂ R) (l : List (∀ n, R n)) (n i : ℕ) : (T.kos l).X n i = iteratedCone (T.X n i) (l.map fun x => x n) := by
  induction l with
  | nil => rfl
  | cons θ l ih =>
    show ((T.kos l).X n i).cone (mulC _ (θ n)) = (iteratedCone (T.X n i) (l.map fun x => x n)).cone (mulC _ (θ n))
    rw [ih]
theorem kills_iff_eventually (T : ComplexTower₂ R) (j : ℕ) (b : ∀ n, R n) : T.KillsCohomology₂ U j b ↔ ∀ i, ∀ᶠ n in (U : Filter ℕ), SendsCocyclesToCoboundaries (T.X n i) j (b n) := by
  simp only [ComplexTower₂.KillsCohomology₂, kilZ_iff_forall_smul_eq_zero]
theorem kills_cone_mul_self (T : ComplexTower₂ R) (x b : ∀ n, R n) (h : ∀ j, T.KillsCohomology₂ U j b) (j : ℕ) : (T.cone x).KillsCohomology₂ U j (b * b) := by
  simp only [kills_iff_eventually] at h ⊢
  intro i
  filter_upwards [h j i, h (j - 1) i] with n h1 h2
  exact cone_sendsCocyclesToCoboundaries_mul _ (x n) j _ _ h1 fun k e => by subst e; exact h2
theorem kil_mul_pow_of_kil_cone (T : ComplexTower₂ R) (x b c : ∀ n, R n) (e : ℕ) (h : ∀ j, (T.cone x).KillsCohomology₂ U j b) (h' : ∀ j, T.KillsCohomology₂ U j (c * x ^ e)) (j : ℕ) :
    T.KillsCohomology₂ U j (c * b ^ e) := by
  simp only [kills_iff_eventually] at h h' ⊢
  intro i
  filter_upwards [h (j + 1) i, h' j i] with n h1 h2
  intro v hv
  have key : ∀ m : ℕ, ∃ a, (T.X n i).d j a = 0 ∧ b n ^ m • v - x n ^ m • a ∈ (T.X n i).B j := fun m => by
    induction m with
    | zero => exact ⟨v, hv, by simp⟩
    | succ m ih =>
      obtain ⟨a, ha, hb⟩ := ih
      obtain ⟨a', ha', hb'⟩ := cone_div _ (x n) j (b n) h1 a ha
      refine ⟨a', ha', ?_⟩
      have := Submodule.add_mem _ (Submodule.smul_mem _ (b n) hb) (Submodule.smul_mem _ (x n ^ m) hb')
      convert this using 1
      module
  obtain ⟨a, ha, hb⟩ := key e
  have := Submodule.add_mem _ (Submodule.smul_mem _ (c n) hb) (h2 a ha)
  convert this using 1
  simp only [Pi.mul_apply, Pi.pow_apply]
  module
theorem exists_kills_koszul_pow (T : ComplexTower₂ R) (l : List (∀ n, R n)) (b : ∀ n, R n) (h : ∀ j, T.KillsCohomology₂ U j b) :
    ∃ e : ℕ, ∀ j, (T.kos l).KillsCohomology₂ U j (b ^ (e + 1)) := by
  induction l with
  | nil => exact ⟨0, fun j => by rw [zero_add, pow_one]; exact h j⟩
  | cons θ l ih =>
    obtain ⟨e, he⟩ := ih
    exact ⟨e + 1 + e, fun j => by rw [add_assoc, pow_add]; exact kills_cone_mul_self _ θ _ he j⟩
end
theorem kosNak : T.KoszulNakayama := by
  intro R _ U T φ z hz hφ
  induction φ with
  | nil => rfl
  | cons x l ih =>
    rw [ih fun y hy => hφ y (List.mem_cons_of_mem _ hy)]
    constructor
    · intro h b hb
      obtain ⟨c, hc, e, he⟩ := hφ x List.mem_cons_self
      obtain ⟨e', he'⟩ := exists_kills_koszul_pow T l _ he
      rw [mul_pow, ← pow_mul] at he'
      rcases hz.mem_or_mem (h _ (kil_mul_pow_of_kil_cone _ x b _ _ hb he')) with h1 | h1
      · exact absurd (hz.mem_of_pow_mem _ h1) hc
      · exact hz.mem_of_pow_mem _ h1
    · intro h b hb
      exact (hz.mem_or_mem (h _ (kills_cone_mul_self _ x b hb))).elim id id
end KoszulNakayamaNullhomotopy
end Classicality
end
end
section

open ChangeOfWeight CategoryTheory MvPolynomial
open NormFunctor (diamondEliminationIdeal)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace CochainQuotientFactorization
open CohomologyKillingQuotient
section
variable {T Γ Y : Type} [CommRing T] [Group Γ] [MulAction Γ Y] (𝒜 ℬ : IntegralDuality.InvariantDownwardFamily Γ Y) {N₂ N₃ : Rep.{0} T Γ}
theorem exists_cochain_lift₃ (w : N₂.V →ₗ[T] N₃.V) (hc : ∀ γ x, w (N₂.ρ γ x) = N₃.ρ γ (w x)) (j : ℕ) (v : IntegralDuality.coch 𝒜.fr ℬ.fr N₃ j)
    (hw : ∀ y, ∃ x, w x = v.1 y) : ∃ c : IntegralDuality.coch 𝒜.fr ℬ.fr N₂ j, ∀ y, w (c.1 y) = v.1 y := by
  have hw' : ∀ y, ∃ x, w x = v.1 y ∧ (v.1 y = 0 → x = 0) := fun y => by
    by_cases h : v.1 y = 0
    · exact ⟨0, by rw [h, map_zero], fun _ => rfl⟩
    · obtain ⟨x, hx⟩ := hw y
      exact ⟨x, hx, fun e => absurd e h⟩
  choose L hL hL0 using hw'
  let c : (Fin (j + 1) → Γ × Y) → N₂.V := fun y => N₂.ρ (y 0).1 (L ((y 0).1⁻¹ • y))
  have eqv : ∀ (γ : Γ) y, c (γ • y) = N₂.ρ γ (c y) := by
    intro γ y
    have h1 : ((γ • y) 0).1 = γ * (y 0).1 := rfl
    have h2 : ((γ • y) 0).1⁻¹ • (γ • y) = (y 0).1⁻¹ • y := by rw [h1, smul_smul, mul_inv_rev, inv_mul_cancel_right]
    show N₂.ρ ((γ • y) 0).1 (L (((γ • y) 0).1⁻¹ • (γ • y))) = N₂.ρ γ (N₂.ρ (y 0).1 (L ((y 0).1⁻¹ • y)))
    rw [h2, h1, map_mul, Module.End.mul_apply]
  have supp : ∀ y, ¬ 𝒜.fr.mem (Set.range y) ∨ ℬ.fr.mem (Set.range y) → c y = 0 := by
    intro y hy
    have : v.1 ((y 0).1⁻¹ • y) = 0 := v.2.2 _ (by rwa [𝒜.fr.smul_iff, ℬ.fr.smul_iff])
    show N₂.ρ _ (L _) = 0
    rw [hL0 _ this, map_zero]
  refine ⟨⟨c, eqv, supp⟩, fun y => ?_⟩
  show w (N₂.ρ (y 0).1 (L ((y 0).1⁻¹ • y))) = v.1 y
  rw [hc, hL, ← v.2.1, smul_smul, mul_inv_cancel, one_smul]
theorem coefficientChangeMap_apply₂ (u : N₂ ⟶ N₃) (j : ℕ) (v : IntegralDuality.coch 𝒜.fr ℬ.fr N₂ j) (y : Fin (j + 1) → Γ × Y) :
    ((coefficientChangeMap 𝒜 ℬ u).f j v).1 y = u.hom.toLinearMap (v.1 y) := by
  show (if 𝒜.fr.mem (Set.range y) then u.hom (v.1 y) else 0) = _
  split_ifs with h
  · rfl
  · rw [v.2.2 y (Or.inl h), map_zero]
theorem exists_cochain_eq_smul (x : T) (j : ℕ) (v : IntegralDuality.coch 𝒜.fr ℬ.fr N₂ j) (h : ∀ y, ∃ w, v.1 y = x • w) :
    ∃ c : IntegralDuality.coch 𝒜.fr ℬ.fr N₂ j, v = x • c := by
  obtain ⟨c, hc⟩ := exists_cochain_lift₃ 𝒜 ℬ (N₂ := N₂) (N₃ := N₂) (x • LinearMap.id) (fun γ z => by simp) j v
    fun y => (h y).imp fun _ e => e.symm
  exact ⟨c, Subtype.ext (funext fun y => (hc y).symm)⟩
theorem gd_coefficientChangeMap (u : N₂ ⟶ N₃) {r N : T} (h : Gd u.hom.toLinearMap r N) (j : ℕ) : Gd ((coefficientChangeMap 𝒜 ℬ u).f j) r N where
  sur v := by
    obtain ⟨c, hc⟩ := exists_cochain_lift₃ 𝒜 ℬ u.hom.toLinearMap (fun γ x => Rep.hom_comm_apply u γ x) j v fun y => h.sur _
    exact ⟨c, Subtype.ext (funext fun y => (coefficientChangeMap_apply₂ 𝒜 ℬ u j c y).trans (hc y))⟩
  ker v hv := exists_cochain_eq_smul 𝒜 ℬ r j v fun y => h.ker _ ((coefficientChangeMap_apply₂ 𝒜 ℬ u j v y).symm.trans (congrArg (fun c => c.1 y) hv))
  pz v := Subtype.ext (funext fun y => (coefficientChangeMap_apply₂ 𝒜 ℬ u j _ y).trans (h.pz (v.1 y)))
  kr v hv := exists_cochain_eq_smul 𝒜 ℬ N j v fun y => h.kr _ (congrArg (fun c => c.1 y) hv)
  kn v hv := exists_cochain_eq_smul 𝒜 ℬ r j v fun y => h.kn _ (congrArg (fun c => c.1 y) hv)
  zz v := Subtype.ext (funext fun y => h.zz (v.1 y))
end

section
variable {A R Γ 𝒢 σ : Type} [CommRing A] [CommRing R] [Group Γ] [Group 𝒢] (P : HeckeMonoidDatum Γ 𝒢 σ)
  {F F' : ModuleCat.{0} A ⥤ Rep.{0} R Γ} (M : FiniteCoefficientModule A P.Δ) (t : FX P F M →ₗ[R] FX P F' M)
  (ha : ∀ x v, t (fm F (M.act x) v) = fm F' (M.act x) (t v))
include ha in
theorem ind_lift (f : IndS P F' M) (h : ∀ g, ∃ x, t x = f.1 g) : ∃ c : IndS P F M, ∀ g, t (c.1 g) = f.1 g := by
  choose L hL using h
  let s : 𝒢 → 𝒢 := fun g => (QuotientGroup.mk g : 𝒢 ⧸ P.K).out
  have hs : ∀ g, g⁻¹ * s g ∈ P.K := fun g => QuotientGroup.eq.1 (QuotientGroup.out_eq' _).symm
  have hk : ∀ g, ∀ k ∈ P.K, s (g * k) = s g := fun g k hk => by
    show Quotient.out _ = Quotient.out _
    rw [QuotientGroup.mk_mul_of_mem g hk]
  refine ⟨⟨fun g => fm F (M.act ⟨_, P.le _ (hs g)⟩) (L (s g)), fun k hk' g => ?_⟩, fun g => ?_⟩
  · beta_reduce
    rw [functorMap_comp₂, ← Module.End.mul_eq_comp, ← map_mul]
    have e1 : s (g * k) = s g := hk g k hk'
    have key : ∀ (x x' : P.Δ) (u u' : FX P F M), (x : 𝒢) = x' → u = u' → fm F (M.act x) u = fm F (M.act x') u' := by
      rintro x x' u u' h rfl; rw [Subtype.ext h]
    exact key _ _ _ _ (by show k * ((g * k)⁻¹ * s (g * k)) = g⁻¹ * s g; rw [e1]; group) (by rw [e1])
  · show t (fm F _ (L (s g))) = _
    rw [ha, hL, ← f.2 _ (hs g) g, mul_inv_cancel_left]
def inducedLinearMap : IndS P F M →ₗ[R] IndS P F' M where
  toFun f := ⟨fun g => t (f.1 g), fun k hk g => by beta_reduce; rw [← ha, f.2 k hk]⟩
  map_add' f f' := Subtype.ext (funext fun g => map_add _ _ _)
  map_smul' c f := Subtype.ext (funext fun g => t.map_smul c _)
theorem inducedLinearMap_indU (a : σ) (f) : inducedLinearMap P M t ha (indU P F M a f) = indU P F' M a (inducedLinearMap P M t ha f) := Subtype.ext (funext fun g => by
  show t (∑ x ∈ P.rep a, _) = ∑ x ∈ P.rep a, fm F' (M.act x) (t (f.1 (g * x)))
  rw [map_sum]; exact Finset.sum_congr rfl fun x _ => ha _ _)
def inducedPolynomialLinearMap : Ind P F M →ₗ[MvPolynomial σ R] Ind P F' M where
  toFun := inducedLinearMap P M t ha
  map_add' := (inducedLinearMap P M t ha).map_add
  map_smul' c f := by
    suffices H : ∀ f : IndS P F M, inducedLinearMap P M t ha (indA P F M c f) = indA P F' M c (inducedLinearMap P M t ha f) from H f
    intro f
    induction c using MvPolynomial.induction_on generalizing f with
    | C r => simp [← MvPolynomial.algebraMap_eq]
    | add p q hp hq => simp [hp, hq]
    | mul_X p a hp => simp [indA_X, hp, inducedLinearMap_indU]
def inducedRepHom (hr : ∀ γ v, t ((F.obj (ModuleCat.of A M.X)).ρ γ v) = (F'.obj (ModuleCat.of A M.X)).ρ γ (t v)) :
    indRep P F M ⟶ indRep P F' M :=
  Rep.ofHom ⟨inducedPolynomialLinearMap P M t ha, fun γ => LinearMap.ext fun f => Subtype.ext (funext fun g => hr γ _)⟩
theorem ind_C (x : R) (f : Ind P F M) : (C x : MvPolynomial σ R) • f = (show IndS P F M from x • (show IndS P F M from f)) := by
  show indA P F M (C x) f = _
  rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]; rfl
theorem ind_C_smul_apply (x : R) (f : Ind P F M) (g : 𝒢) : ((C x : MvPolynomial σ R) • f).1 g = x • f.1 g := by
  rw [ind_C]; rfl
theorem ind_div (x : R) (f : Ind P F M) (h : ∀ g, ∃ w, f.1 g = x • w) : ∃ c : Ind P F M, f = (C x : MvPolynomial σ R) • c := by
  obtain ⟨c, hc⟩ := ind_lift P (F := F) (F' := F) M (x • LinearMap.id) (fun γ z => by simp) f
    fun y => (h y).imp fun _ e => e.symm
  exact ⟨c, Subtype.ext (funext fun g => ((ind_C_smul_apply P M x c g).trans (hc g)).symm)⟩
theorem gd_inducedPolynomialLinearMap {r N : R} (h : Gd t r N) : Gd (inducedPolynomialLinearMap P M t ha) (C r : MvPolynomial σ R) (C N) where
  sur v := by
    obtain ⟨c, hc⟩ := ind_lift P M t ha v fun y => h.sur _
    exact ⟨c, Subtype.ext (funext hc)⟩
  ker v hv := ind_div P M r v fun g => h.ker _ (congrArg (fun c => c.1 g) hv)
  pz v := Subtype.ext (funext fun g => (congrArg t (ind_C_smul_apply P M r v g)).trans (h.pz _))
  kr v hv := ind_div P M N v fun g => h.kr _ ((ind_C_smul_apply P M r v g).symm.trans (congrArg (fun c => c.1 g) hv))
  kn v hv := ind_div P M r v fun g => h.kn _ ((ind_C_smul_apply P M N v g).symm.trans (congrArg (fun c => c.1 g) hv))
  zz v := Subtype.ext (funext fun g => by rw [ind_C_smul_apply, ind_C_smul_apply]; exact h.zz _)
end

section
variable {R ι V : Type} [CommRing R] [AddCommGroup V] [Module R V] {δ : ι → Rˣ} {P : ι → R} {l : ι}
theorem elim_le (δ : ι → Rˣ) (P : ι → R) (S : Set ι) : relationIdealOn δ P S ≤ diamondEliminationIdeal δ P :=
  Ideal.span_mono (Set.image_subset_range _ _)
def smulTopQuotientFactor (V : Type) [AddCommGroup V] [Module R V] {I J : Ideal R} (h : I ≤ J) :
    (V ⧸ (I • ⊤ : Submodule R V)) →ₗ[R] V ⧸ (J • ⊤ : Submodule R V) := Submodule.factor (Submodule.smul_mono h le_rfl)
theorem geometric_sum_condition_quotientFactor (M : ℕ) (y : R) (hy : ∀ v : V, (y * (1 + P l)) • v = v ∧ (δ l * y) ^ M • v = v)
    (he : ∀ v : V ⧸ (relationIdealOn δ P {l}ᶜ • ⊤ : Submodule R V),
      (((δ l : R) * y - 1) • v = 0 → ∃ v', v = (∑ i ∈ Finset.range M, ((δ l : R) * y) ^ i) • v') ∧
      ((∑ i ∈ Finset.range M, ((δ l : R) * y) ^ i) • v = 0 → ∃ v', v = ((δ l : R) * y - 1) • v')) :
    Gd (smulTopQuotientFactor V (elim_le δ P {l}ᶜ)) ((δ l : R) - 1 - P l) (∑ i ∈ Finset.range M, ((δ l : R) * y) ^ i) := by
  have h1 : ∀ v : V ⧸ (relationIdealOn δ P {l}ᶜ • ⊤ : Submodule R V), (y * (1 + P l)) • v = v ∧ (δ l * y) ^ M • v = v := fun v => by
    induction v using Submodule.Quotient.induction_on with
    | H v => exact ⟨congrArg Submodule.Quotient.mk (hy v).1, congrArg Submodule.Quotient.mk (hy v).2⟩
  have h2 : ∀ v : V ⧸ (relationIdealOn δ P {l}ᶜ • ⊤ : Submodule R V), ((δ l : R) * y - 1) • v = ((δ l : R) - 1 - P l) • y • v := fun v => by
    rw [← mul_smul, show ((δ l : R) - 1 - P l) * y = δ l * y - y * (1 + P l) by ring, sub_smul, sub_smul, (h1 v).1, one_smul]
  have h3 : ∀ v : V ⧸ (relationIdealOn δ P {l}ᶜ • ⊤ : Submodule R V), ((δ l : R) - 1 - P l) • v = ((δ l : R) * y - 1) • (1 + P l) • v :=
    fun v => by rw [h2, ← mul_smul y, (h1 v).1]
  have hr : (δ l : R) - 1 - P l ∈ diamondEliminationIdeal δ P := Ideal.subset_span ⟨l, rfl⟩
  have hle : diamondEliminationIdeal δ P ≤ relationIdealOn δ P {l}ᶜ ⊔ Ideal.span {(δ l : R) - 1 - P l} := Ideal.span_le.2 (by
    rintro _ ⟨k, rfl⟩
    by_cases hk : k = l
    · subst hk; exact Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)
    · exact Ideal.mem_sup_left (Ideal.subset_span ⟨k, hk, rfl⟩))
  refine ⟨Submodule.factor_surjective (Submodule.smul_mono (elim_le δ P {l}ᶜ) le_rfl), fun v hv => ?_, fun v => ?_, fun v hv => (he v).1 ?_, fun v hv => ?_, fun v => ?_⟩
  · induction v using Submodule.Quotient.induction_on with
    | H v =>
      have hv' : v ∈ (diamondEliminationIdeal δ P • ⊤ : Submodule R V) := (Submodule.Quotient.mk_eq_zero _).1 hv
      refine Submodule.smul_induction_on hv' (fun a ha x _ => ?_) ?_
      · obtain ⟨a₁, h₁, a₂, h₂, rfl⟩ := Submodule.mem_sup.1 (hle ha)
        obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 h₂
        refine ⟨Submodule.Quotient.mk (c • x), (Submodule.Quotient.eq _).2 ?_⟩
        rw [add_smul, mul_comm c, mul_smul, add_sub_cancel_right]
        exact Submodule.smul_mem_smul h₁ trivial
      · rintro x z ⟨w, hw⟩ ⟨w', hw'⟩
        exact ⟨w + w', by rw [Submodule.Quotient.mk_add, hw, hw', smul_add]⟩
  · induction v using Submodule.Quotient.induction_on with
    | H v => exact (Submodule.Quotient.mk_eq_zero _).2 (Submodule.smul_mem_smul hr trivial)
  · rw [h2, smul_comm, hv, smul_zero]
  · obtain ⟨w, hw⟩ := (he v).2 hv
    exact ⟨y • w, hw.trans (h2 w)⟩
  · rw [h3, ← mul_smul, geom_sum_mul, sub_smul, (h1 _).2, one_smul, sub_self]
end
end CochainQuotientFactorization
end Classicality
end
end
section

open ChangeOfWeight CategoryTheory MvPolynomial
open NormFunctor (diamondEliminationIdeal)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace RelationQuotientComplexes
open CohomologyKillingQuotient KoszulNakayamaNullhomotopy CochainQuotientFactorization
section
variable {A R Γ 𝒢 σ Y ι : Type} [CommRing A] [CommRing R] [Group Γ] [Group 𝒢] [MulAction Γ Y]
  (C₀ : ModuleCat.{0} A ⥤ Rep.{0} R Γ) (P : HeckeMonoidDatum Γ 𝒢 σ) (𝒜 ℬ : IntegralDuality.InvariantDownwardFamily Γ Y) (Mq : FiniteCoefficientModule A P.Δ)
def qT {I J : Ideal R} (h : I ≤ J) : FX P (C₀ ⋙ idealQuotientRepFunctor I) Mq →ₗ[R] FX P (C₀ ⋙ idealQuotientRepFunctor J) Mq := smulTopQuotientFactor _ h
theorem qT_fm_act {I J : Ideal R} (h : I ≤ J) (x : P.Δ) (v) :
    qT C₀ P Mq h (fm (C₀ ⋙ idealQuotientRepFunctor I) (Mq.act x) v) = fm (C₀ ⋙ idealQuotientRepFunctor J) (Mq.act x) (qT C₀ P Mq h v) := by
  induction v using Submodule.Quotient.induction_on; rfl
theorem qT_rho_comm {I J : Ideal R} (h : I ≤ J) (γ : Γ) (v) :
    qT C₀ P Mq h (((C₀ ⋙ idealQuotientRepFunctor I).obj (ModuleCat.of A Mq.X)).ρ γ v) =
      ((C₀ ⋙ idealQuotientRepFunctor J).obj (ModuleCat.of A Mq.X)).ρ γ (qT C₀ P Mq h v) := by
  induction v using Submodule.Quotient.induction_on; rfl
def qH {I J : Ideal R} (h : I ≤ J) : indRep P (C₀ ⋙ idealQuotientRepFunctor I) Mq ⟶ indRep P (C₀ ⋙ idealQuotientRepFunctor J) Mq :=
  inducedRepHom P Mq (qT C₀ P Mq h) (qT_fm_act C₀ P Mq h) (qT_rho_comm C₀ P Mq h)
theorem relation_exact_on_complexes (m : ℕ) (δ : ι → Rˣ) (Q : ι → R) (l : ι) (I : Ideal R) (hI : I = relationIdealOn δ Q {l}ᶜ)
    (hct : CTv C₀ m δ Q) : ∃ N : R, ∀ j, Gd ((coefficientChangeMap 𝒜 ℬ (qH C₀ P Mq (hI ▸ elim_le δ Q {l}ᶜ))).f j)
      (C ((δ l : R) - 1 - Q l) : MvPolynomial σ R) (C N) := by
  subst hI
  obtain ⟨y, hy⟩ := hct
  obtain ⟨h1, h2⟩ := hy (ModuleCat.of A Mq.X) Mq.fin
  exact ⟨_, fun j => gd_coefficientChangeMap 𝒜 ℬ _ (gd_inducedPolynomialLinearMap P Mq _ _ (geometric_sum_condition_quotientFactor m (y l) (fun v => h1 l v) (h2 {l}ᶜ l (by simp)))) j⟩
def mix (Pl Pl' : ι → R) (S : Finset ι) : ι → R := fun l => if l ∈ (S : Set ι) then Pl l else Pl' l
def cxE (Q : ι → R) (δ : ι → Rˣ) (l : List (MvPolynomial σ R)) : NonnegCochainComplex (MvPolynomial σ R) :=
  iteratedCone (cyC 𝒜 ℬ (indRep P (C₀ ⋙ idealQuotientRepFunctor (diamondEliminationIdeal δ Q)) Mq)) l
theorem core [Fintype ι] (m : ℕ) (δ : ι → Rˣ) (Pl Pl' : ι → R) (hct : ∀ S : Set ι, CTv C₀ m δ fun l => if l ∈ S then Pl l else Pl' l)
    (φ : List R) (hd : ∀ l, Pl l - Pl' l ∈ Ideal.span {x | x ∈ φ}) (θ : List (MvPolynomial σ R)) (D : ℕ) (b : MvPolynomial σ R)
    (h : ∀ j ≤ D, SendsCocyclesToCoboundaries (cxE C₀ P 𝒜 ℬ Mq Pl' δ (φ.map C ++ θ)) j b) :
    ∀ j ≤ D, SendsCocyclesToCoboundaries (cxE C₀ P 𝒜 ℬ Mq Pl δ (φ.map C ++ θ)) j (b ^ (2 * (D + 1)) ^ Fintype.card ι) := by
  have key : ∀ S : Finset ι, ∀ j ≤ D, SendsCocyclesToCoboundaries (cxE C₀ P 𝒜 ℬ Mq (mix Pl Pl' S) δ (φ.map C ++ θ)) j (b ^ (2 * (D + 1)) ^ S.card) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      have e : mix Pl Pl' ∅ = Pl' := funext fun l => if_neg (by simp)
      rw [e]; simpa using h
    | insert a S ha ih =>
      have e1 : ∀ l, l ≠ a → mix Pl Pl' (insert a S) l = mix Pl Pl' S l := fun l hl => by
        simp only [mix, Finset.coe_insert, Set.mem_insert_iff, hl, false_or]
      have e2 : mix Pl Pl' (insert a S) a = Pl a := if_pos (by simp)
      have e3 : mix Pl Pl' S a = Pl' a := if_neg (by simpa using ha)
      have hI : relationIdealOn δ (mix Pl Pl' (insert a S)) {a}ᶜ = relationIdealOn δ (mix Pl Pl' S) {a}ᶜ := by
        unfold relationIdealOn; congr 1
        exact Set.image_congr fun l hl => by rw [e1 l hl]
      obtain ⟨N, hN⟩ := relation_exact_on_complexes C₀ P 𝒜 ℬ Mq m δ (mix Pl Pl' (insert a S)) a _ rfl (by convert hct ((insert a S : Finset ι) : Set ι) with x; simp only [mix]; congr)
      obtain ⟨N', hN'⟩ := relation_exact_on_complexes C₀ P 𝒜 ℬ Mq m δ (mix Pl Pl' S) a _ hI (by convert hct (S : Set ι) with x; simp only [mix]; congr)
      have hr : (C ((δ a : R) - 1 - mix Pl Pl' S a) : MvPolynomial σ R) - C ((δ a : R) - 1 - mix Pl Pl' (insert a S) a) ∈
          Ideal.span {x | x ∈ φ.map C ++ θ} := by
        rw [e2, e3, ← map_sub, show (δ a : R) - 1 - Pl' a - ((δ a : R) - 1 - Pl a) = Pl a - Pl' a by ring]
        have := Ideal.mem_map_of_mem (C : R →+* MvPolynomial σ R) (hd a)
        rw [Ideal.map_span] at this
        refine Ideal.span_mono ?_ this
        rintro _ ⟨x, hx, rfl⟩
        exact List.mem_append_left _ (List.mem_map_of_mem hx)
      have := step hN hN' (φ.map C ++ θ) hr D _ ih
      intro j hj
      rw [Finset.card_insert_of_notMem ha, pow_succ, pow_mul]
      exact this j hj
  have e : mix Pl Pl' Finset.univ = Pl := funext fun l => if_pos (by simp)
  have := key Finset.univ
  rwa [e, Finset.card_univ] at this
end
end RelationQuotientComplexes
end Classicality
end
end
section

open ChangeOfWeight Filter CategoryTheory MvPolynomial
open NormFunctor (diamondEliminationIdeal)
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace KoszulKillingAssembly
open CohomologyKillingQuotient KoszulNakayamaNullhomotopy RelationQuotientComplexes
theorem kilZ_kos_iff_kilZ_kosC {R : ℕ → Type} [∀ n, CommRing (R n)] (T : ComplexTower₂ R) (l : List (∀ n, R n)) (n i j : ℕ) (b : R n) :
    SendsCocyclesToCoboundaries ((T.kos l).X n i) j b ↔ SendsCocyclesToCoboundaries (iteratedCone (T.X n i) (l.map fun x => x n)) j b := by rw [kos_X]
end KoszulKillingAssembly
open CohomologyKillingQuotient KoszulNakayamaNullhomotopy RelationQuotientComplexes KoszulKillingAssembly in
theorem kSwap_holds : T.KoszulFamilyChange := by
  intro A Γ 𝒢 σ Y _ _ _ _ U R _ 𝒞 P 𝒜 ℬ ι _ ℰ ℰ' M δ Pl Pl' N φ θ D hS hE hE' hCT hd hTC hTE
  set L := φ.map (cR σ) ++ θ with hL
  refine ⟨(2 * (D + L.length + 1)) ^ Fintype.card ι, fun b hb j => ?_⟩
  have eL : ∀ n, L.map (fun x => x n) = (φ.map fun y => y n).map C ++ θ.map (fun x => x n) := fun n => by
    simp [hL, List.map_map, Function.comp_def, cR]
  have eX : ∀ (𝒳 : PrimeToPFunctor A Γ U R) (Q : ∀ n, ι → R n), (∀ n, 𝒳.F n = 𝒞.F n ⋙ idealQuotientRepFunctor (diamondEliminationIdeal (δ n) (Q n))) → ∀ n i,
      ((𝒳.tw P N).cy 𝒜 ℬ).X n i = cyC 𝒜 ℬ (indRep P (𝒞.F n ⋙ idealQuotientRepFunctor (diamondEliminationIdeal (δ n) (Q n))) (N.q i)) := fun 𝒳 Q hF n i => by
    show cyC 𝒜 ℬ (indRep P (𝒳.F n) (N.q i)) = _
    rw [hF n]
  rw [kills_iff_eventually]
  intro i
  by_cases hj : j ≤ D + L.length
  · have hall : ∀ᶠ n in (U : Filter ℕ), ∀ k ∈ Finset.range (D + L.length + 1),
        SendsCocyclesToCoboundaries (((ℰ'.tw P N).cy 𝒜 ℬ).kos L |>.X n i) k (b n) :=
      (Filter.eventually_all_finset _).2 fun k _ => (kills_iff_eventually _ _ _).1 (hb k) i
    filter_upwards [hall] with n hn
    rw [kilZ_kos_iff_kilZ_kosC, eL, eX ℰ Pl hE.F n i]
    have h' : ∀ k ≤ D + L.length, SendsCocyclesToCoboundaries (cxE (𝒞.F n) P 𝒜 ℬ (N.q i) (Pl' n) (δ n) ((φ.map fun y => y n).map C ++
        θ.map (fun x => x n))) k (b n) := fun k hk => by
      have := hn k (Finset.mem_range.2 (by omega))
      rwa [kilZ_kos_iff_kilZ_kosC, eL, eX ℰ' Pl' hE'.F n i] at this
    exact core (𝒞.F n) P 𝒜 ℬ (N.q i) (M n) (δ n) (Pl n) (Pl' n) (fun S => hCT S n) (φ.map fun y => y n)
      (fun l => by
        convert hd n l using 2
        ext x
        simp [List.mem_map, eq_comm]) _ _ _ h' j hj
  · have hSe : ℰ.Sees N := by unfold PrimeToPFunctor.Sees; rw [hE.I]; exact hS
    have hall : ∀ᶠ n in (U : Filter ℕ), ∀ k ∈ Finset.range (j + 1), D < k → SendsCocyclesToCoboundaries (((ℰ.tw P N).cy 𝒜 ℬ).X n i) k 1 :=
      (Filter.eventually_all_finset _).2 fun k _ => by
        by_cases hk : D < k
        · filter_upwards [(kills_iff_eventually _ _ _).1 (hTE k hk N hSe) i] with n hn _
          have e : (cR σ (1 : ∀ n, R n)) n = 1 := map_one C
          rwa [e] at hn
        · exact Filter.Eventually.of_forall fun n h => absurd h hk
    filter_upwards [hall] with n hn
    have := (kos_top _ (L.map fun x => x n) j fun k hk hk' => hn k (Finset.mem_range.2 (by omega))
      (by rw [List.length_map] at hk'; omega)).mul (b n ^ (2 * (D + L.length + 1)) ^ Fintype.card ι)
    rw [mul_one, ← kilZ_kos_iff_kilZ_kosC] at this
    exact this
theorem kosNak_holds : T.KoszulNakayama := KoszulNakayamaNullhomotopy.kosNak
end Classicality
end
end
