import Gln.Functoriality.SmallRank.PadicHodgeTheory.CrystallineComparison.EtaleCohomology
import Gln.Functoriality.SmallRank.EtaleCohomology.WeilCohomology.FiniteLevel
import Gln.Functoriality.SmallRank.EtaleCohomology.Pushforward.FiniteMorphisms
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.PeriodSheaf.DirectImageExt

set_option maxHeartbeats 200000

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry PadicHodge PerfectRingCohomology

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison

variable {p : ℕ} [Fact p.Prime]

variable {X P : Scheme.{0}} (ι : X ⟶ P) (n : ℕ)

variable (p) in
abbrev DirectImageZModPow : EtaleCohomologyTheory.Sh ℤ_[p] P := (EtaleCohomologyTheory.push ℤ_[p] ι).obj (cZ p X n)

variable (p) in
def βz : cZ p P n ⟶ DirectImageZModPow p ι n := (EtaleCohomologyTheory.etalePullbackPushAdj ℤ_[p] ι).homEquiv _ _ ((EtaleCohomologyTheory.constantSheafPullbackIso ℤ_[p] ι).hom.app (EtaleSheafToFunctor.ZModPowModule p n))

variable (p) in
def κz : (EtaleCohomologyTheory.pb ℤ_[p] ι).obj (DirectImageZModPow p ι n) ⟶ cZ p X n := (EtaleCohomologyTheory.etalePullbackPushAdj ℤ_[p] ι).counit.app _

def restrictDirectImageClass {i : ℕ} (x : Ext (EtaleCohomologyTheory.one ℤ_[p] P) (DirectImageZModPow p ι n) i) : PerfectRingCohomology.EtaleCohomologyModPower p X i n :=
  (Ext.mk₀ ((EtaleCohomologyTheory.constantSheafPullbackIso ℤ_[p] ι).inv.app (ModuleCat.of ℤ_[p] ℤ_[p]))).comp
    ((x.mapExactFunctor (EtaleCohomologyTheory.pb ℤ_[p] ι)).comp (Ext.mk₀ (κz p ι n)) (add_zero i)) (zero_add i)

theorem restrictDirectImageClass_add {i : ℕ} (x y : Ext (EtaleCohomologyTheory.one ℤ_[p] P) (DirectImageZModPow p ι n) i) : restrictDirectImageClass ι n (x + y) = restrictDirectImageClass ι n x + restrictDirectImageClass ι n y := by
  unfold restrictDirectImageClass
  rw [Ext.mapExactFunctor_add, Ext.add_comp, Ext.comp_add]

theorem βz_κz : (EtaleCohomologyTheory.pb ℤ_[p] ι).map (βz p ι n) ≫ κz p ι n = (EtaleCohomologyTheory.constantSheafPullbackIso ℤ_[p] ι).hom.app (EtaleSheafToFunctor.ZModPowModule p n) :=
  EtaleCohomologyTheory.map_homEquiv_comp_counit (EtaleCohomologyTheory.etalePullbackPushAdj ℤ_[p] ι) _

theorem subsingleton_Bz_obj_of_not_mem_range (U : P.Etale) (h : ∀ x : U.left, EtaleCohomologyTheory.eh U x ∉ Set.range ι) : Subsingleton ((DirectImageZModPow p ι n).obj.obj (Opposite.op U)) :=
  Push.push_van ι _ U h

theorem exists_directImage_iso_restrictScalars : ∃ B' : EtaleCohomologyTheory.Sh (ZMod (p ^ n)) P, Nonempty (DirectImageZModPow p ι n ≅ (EtaleCohomologyTheory.restrictScalarsSheaf (PadicInt.toZModPow n) P).obj B') :=
  Push.exists_push_const_iso_restrictScalars ι (M := ModuleCat.of (ZMod (p ^ n)) (ZMod (p ^ n))) ⟨AddEquiv.refl _, fun _ _ => rfl⟩

theorem restrictDirectImageClass_surjective [IsClosedImmersion ι] (i : ℕ) : Function.Surjective (restrictDirectImageClass (p := p) ι n (i := i)) := fun y =>
  Push.ext_adj (EtaleCohomologyTheory.etalePullbackPushAdj ℤ_[p] ι) ((EtaleCohomologyTheory.constantSheafPullbackIso ℤ_[p] ι).app (ModuleCat.of ℤ_[p] ℤ_[p])) y

theorem epi_βz [IsClosedImmersion ι] : Epi (βz p ι n) := by
  refine Push.epi_of_isIso ι _ ?_
  have h1 : IsIso (κz p ι n) := EtaleCohomologyTheory.isIso_counit_closed4j _
  have h2 : IsIso ((EtaleCohomologyTheory.pb ℤ_[p] ι).map (βz p ι n) ≫ κz p ι n) := by
    rw [βz_κz]; exact ((EtaleCohomologyTheory.constantSheafPullbackIso ℤ_[p] ι).app _).isIso_hom
  exact IsIso.of_isIso_comp_right _ (κz p ι n)

end ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison
