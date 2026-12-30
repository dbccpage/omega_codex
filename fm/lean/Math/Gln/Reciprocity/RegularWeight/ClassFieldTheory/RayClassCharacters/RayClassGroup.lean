import Gln.Reciprocity.RegularWeight.ClassFieldTheory.RayClassCharacters.Statements
import Gln.Functoriality.SmallRank.ClassFieldTheory.Reciprocity.Chebotarev
import Gln.Functoriality.SmallRank.ClassFieldTheory.ArtinMap.GlobalNorm
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.LocalField
import Gln.Functoriality.SmallRank.ClassFieldTheory.Reciprocity.FirstInequality
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.GlobalInducedFamily
section
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions
open AutomorphyLiftingStatement hiding Pl
set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace RayClassGroupDefs
def RayGrp : Prop := ∀ (L : Fld) [NumberField L] [IsCMField L] (T : Finset (Pl L)) (e : Pl L → ℕ),
  ∃ U : Subgroup (WeilDeligneTheory.IdeleGroup₄ L), IsOpen (U : Set (WeilDeligneTheory.IdeleGroup₄ L)) ∧ U.FiniteIndex ∧ (WeilDeligneTheory.principalIdele₄ L).range ≤ U ∧
    (∀ (w : Pl L) (b : (Fv L w)ˣ) (a : WeilDeligneTheory.IdeleGroup₄ L), w ∉ T → ‖(b : Fv L w)‖ = 1 → WeilDeligneTheory.IsLocalIdeleAtFinitePlace w b a → a ∈ U) ∧
    ∀ a ∈ U, ∃ γ : Lˣ, (∀ v ∈ T, ‖algebraMap L (Fv L v) γ - a.2.val v‖ ≤ ‖(SymplecticTransfer.unif v : Fv L v)‖ ^ e v * ‖a.2.val v‖) ∧
      ∀ u ∉ T, ‖algebraMap L (Fv L u) γ‖ = ‖a.2.val u‖
def LocalGlobalArtinCompatibility : Prop := ∀ (L : Fld) [NumberField L] (w : Pl L) (P : Ideal Zb), TameTaylorWilesSystems.Ov w P →
  (∀ g : Gal L, (g : G) ∈ Ine P → ∃ b : (Fv L w)ˣ, ‖(b : Fv L w)‖ = 1 ∧
    ∀ a, WeilDeligneTheory.IsLocalIdeleAtFinitePlace w b a → WeilDeligneTheory.globalArtinMap₂ L a = WeilDeligneTheory.toAb g) ∧
  ∀ g : Gal L, IsFrob L P g → ∃ b : (Fv L w)ˣ, ‖(b : Fv L w)‖ = ‖(SymplecticTransfer.unif w : Fv L w)‖ ∧
    ∀ a, WeilDeligneTheory.IsLocalIdeleAtFinitePlace w b a → WeilDeligneTheory.globalArtinMap₂ L a = WeilDeligneTheory.toAb g
end RayClassGroupDefs
end Classicality
end
end
section
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions
open AutomorphyLiftingStatement hiding Pl
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace RayClassFieldAssembly
variable {L : Fld} [NumberField L]
lemma toAb_hom {H : Subgroup G} (g : H) : WeilDeligneTheory.toAb g = QuotientGroup.mk' _ g := rfl
lemma toAb_list {H : Subgroup G} {k : ℕ} (f : Fin k → H) :
    WeilDeligneTheory.toAb (List.ofFn f).prod = ∏ i, WeilDeligneTheory.toAb (f i) := by
  rw [toAb_hom, map_list_prod, List.map_ofFn, List.prod_ofFn]; rfl
lemma val_list {H : Subgroup G} {k : ℕ} (f : Fin k → H) :
    ((List.ofFn f).prod : G) = (List.ofFn fun i => (f i : G)).prod := by
  rw [← H.subtype_apply, map_list_prod, List.map_ofFn]; rfl
lemma eval_prod_local_ideles (T : Finset (Pl L)) (x : ∀ v : Pl L, (Fv L v)ˣ) (v : Pl L) :
    WeilDeligneTheory.evI v (∏ u ∈ T, WeilDeligneTheory.F.atI u (x u)) = if v ∈ T then x v else 1 := by
  rw [map_prod]
  split_ifs with h
  · rw [Finset.prod_eq_single_of_mem v h fun u _ e => (WeilDeligneTheory.F.isLocalIdeleAtFinitePlace_localIdele u _).ne e.symm, (WeilDeligneTheory.F.isLocalIdeleAtFinitePlace_localIdele v _).self]
  · exact Finset.prod_eq_one fun u hu => (WeilDeligneTheory.F.isLocalIdeleAtFinitePlace_localIdele u _).ne (by rintro rfl; exact h hu)
lemma norm_eval_local_idele (w v : Pl L) (b : (Fv L w)ˣ) :
    ‖(WeilDeligneTheory.evI v (WeilDeligneTheory.F.atI w b) : Fv L v)‖ = if v = w then ‖(b : Fv L w)‖ else 1 := by
  split_ifs with h
  · subst h; rw [(WeilDeligneTheory.F.isLocalIdeleAtFinitePlace_localIdele v b).self]
  · rw [(WeilDeligneTheory.F.isLocalIdeleAtFinitePlace_localIdele w b).ne h]; simp
lemma prod_zpow {ι : Type} (r : ℝ) (s : Finset ι) (f : ι → ℤ) (h : r ≠ 0) :
    ∏ i ∈ s, r ^ f i = r ^ ∑ i ∈ s, f i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, zpow_add₀ h]
lemma norm_off {k : ℕ} (w : Fin k → Pl L) (b : ∀ i, (Fv L (w i))ˣ) (n : Fin k → ℤ)
    (hb : ∀ i, ‖(b i : Fv L (w i))‖ = ‖(SymplecticTransfer.unif (w i) : Fv L (w i))‖) (u : Pl L) :
    ‖(WeilDeligneTheory.evI u (∏ i, WeilDeligneTheory.F.atI (w i) (b i) ^ n i) : Fv L u)‖ =
      ‖(SymplecticTransfer.unif u : Fv L u)‖ ^ (∑ i, Finsupp.single (w i) (n i)) u := by
  rw [map_prod, Units.coe_prod, norm_prod, Finsupp.finsetSum_apply,
    ← prod_zpow _ _ _ (norm_ne_zero_iff.2 (Units.ne_zero _))]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [map_zpow, Units.val_zpow_eq_zpow_val, norm_zpow, norm_eval_local_idele, Finsupp.single_apply]
  split_ifs with h1 h2 h2
  · subst h1; rw [hb]
  · exact absurd h1.symm h2
  · exact absurd h2.symm h1
  · simp
theorem rayClassFieldExists_of_localArtin (hG : RayClassGroupDefs.RayGrp) (hA : RayClassGroupDefs.LocalGlobalArtinCompatibility) : T.RayClassFieldExists := by
  intro L _ _ T e
  have hc : WeilDeligneTheory.CFT := ClassFieldsTheory.classFieldTheory_of_reciprocity
  obtain ⟨U, hUo, hUi, hUp, hUu, hUg⟩ := hG L T e
  obtain ⟨N, hN, hNe⟩ := hc.ge L U hUo hUi hUp
  have key : ∀ a (g : Gal L), WeilDeligneTheory.globalArtinMap₂ L a = WeilDeligneTheory.toAb g → ((g : G) ∈ Gal N ↔ a ∈ U) := fun a g h =>
    (((hc.gr L).2.2 N hN).1 a g h).trans (hNe a).symm
  refine ⟨N, hN.2.1, fun w P hw hP g hg => ?_, hN.2.2, fun g hg h hh => ?_, fun x => ?_⟩
  · obtain ⟨b, hb1, hb⟩ := (hA L w P hP).1 ⟨g, (Subgroup.mem_inf.1 hg).2⟩ (Subgroup.mem_inf.1 hg).1
    obtain ⟨a, ha⟩ := WeilDeligneTheory.exists_isLocalIdeleAtFinitePlace w b
    exact (key a _ (hb a ha)).2 (hUu w b a hw hb1 ha)
  · have h1 := hN.2.2 g hg h (Subgroup.mem_inf.1 hh).1
    simpa [mul_assoc] using mul_mem h1 (Subgroup.mem_inf.1 hh).2
  · set ax : WeilDeligneTheory.IdeleGroup₄ L := ∏ u ∈ T, WeilDeligneTheory.F.atI u (x u) with hax
    obtain ⟨g, hg1, hgA⟩ : ∃ g : Gal L, ((∀ v ∈ T, x v = 1) → g = 1) ∧ WeilDeligneTheory.globalArtinMap₂ L ax = WeilDeligneTheory.toAb g⁻¹ := by
      by_cases hx : ∀ v ∈ T, x v = 1
      · refine ⟨1, fun _ => rfl, ?_⟩
        rw [hax, Finset.prod_eq_one fun v hv => by rw [hx v hv, map_one], map_one, inv_one]; rfl
      · obtain ⟨g0, hg0⟩ := WeilDeligneTheory.F.toAb_surj (WeilDeligneTheory.globalArtinMap₂ L ax)
        exact ⟨g0⁻¹, fun h => absurd h hx, by rw [inv_inv]; exact hg0⟩
    refine ⟨g, g.2, fun h => by rw [hg1 h]; rfl, fun k w φ n hw hmem => ?_⟩
    choose P hP hF using fun i => (hw i).2
    choose b hb hbA using fun i => (hA L (w i) (P i) (hP i)).2 ⟨φ i, (hF i).1⟩ (hF i)
    set a : WeilDeligneTheory.IdeleGroup₄ L := ax * ∏ i, WeilDeligneTheory.F.atI (w i) (b i) ^ n i with ha
    let gg : Gal L := g⁻¹ * (List.ofFn fun i => (⟨φ i, (hF i).1⟩ : Gal L) ^ n i).prod
    have hgg : (gg : G) = (g : G)⁻¹ * (List.ofFn fun i => φ i ^ n i).prod := by
      simp only [gg, Subgroup.coe_mul, Subgroup.coe_inv, val_list, Subgroup.coe_zpow]
    have hA' : WeilDeligneTheory.globalArtinMap₂ L a = WeilDeligneTheory.toAb gg := by
      rw [ha, map_mul, hgA, map_prod]
      simp only [gg, WeilDeligneTheory.F.toAb_mul, toAb_list, WeilDeligneTheory.F.toAb_zpow, map_zpow]
      congr 1
      exact Finset.prod_congr rfl fun i _ => by rw [hbA i _ (WeilDeligneTheory.F.isLocalIdeleAtFinitePlace_localIdele _ _)]
    obtain ⟨γ, hT, hO⟩ := hUg a ((key a gg hA').1 (by rw [hgg]; exact hmem))
    have hoff : ∀ v ∈ T, ∀ i, WeilDeligneTheory.evI v (WeilDeligneTheory.F.atI (w i) (b i)) = 1 := fun v hv i =>
      (WeilDeligneTheory.F.isLocalIdeleAtFinitePlace_localIdele _ _).ne (by rintro rfl; exact (hw i).1 hv)
    refine ⟨γ, fun v hv => ?_, fun u hu => ?_⟩
    · have hav : WeilDeligneTheory.evI v a = x v := by
        rw [ha, map_mul, eval_prod_local_ideles, if_pos hv, map_prod,
          Finset.prod_eq_one fun i _ => by rw [map_zpow, hoff v hv i, one_zpow], mul_one]
      have h1 : ‖algebraMap L (Fv L v) γ - (WeilDeligneTheory.evI v a : Fv L v)‖ ≤
          ‖(SymplecticTransfer.unif v : Fv L v)‖ ^ e v * ‖(WeilDeligneTheory.evI v a : Fv L v)‖ := hT v hv
      rw [hav] at h1
      have hx0 : 0 < ‖((x v : (Fv L v)ˣ) : Fv L v)‖ := norm_pos_iff.2 (Units.ne_zero _)
      rw [show algebraMap L (Fv L v) γ * (((x v)⁻¹ : (Fv L v)ˣ) : Fv L v) - 1 =
          (algebraMap L (Fv L v) γ - (x v : Fv L v)) * (((x v)⁻¹ : (Fv L v)ˣ) : Fv L v) by
        rw [sub_mul, Units.mul_inv]]
      rw [norm_mul, Units.val_inv_eq_inv_val, norm_inv, ← div_eq_mul_inv, div_le_iff₀ hx0]
      exact h1
    · rw [hO u hu, ← WeilDeligneTheory.coe_ideleComponent₃, ha, map_mul, eval_prod_local_ideles, if_neg hu, one_mul]
      exact norm_off w b n hb u
end RayClassFieldAssembly
end Classicality
end
end
section
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions
open AutomorphyLiftingStatement hiding Pl
set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace ArtinMapLocalIdele
variable {L : Fld} [NumberField L]
lemma norm_eq_zpow_neg_order (w : Pl L) (a : (Fv L w)ˣ) : ‖(a : Fv L w)‖ = SymplecticTransfer.qv w ^ (-WeilDeligneTheory.F.od a) :=
  SymplecticTransfer.norm_of_val w (WeilDeligneTheory.F.completion_valued_eq_exp_neg_ord₂ a)
theorem locArt_holds : RayClassGroupDefs.LocalGlobalArtinCompatibility := by
  intro L _ w P hP
  have := hP.1
  have hc : WeilDeligneTheory.CFT := ClassFieldsTheory.classFieldTheory_of_reciprocity
  let x : WeilDeligneTheory.Pt := ⟨L, inferInstance, w, P, hP.1, hP.2⟩
  have hp : WeilDeligneTheory.IsPhiL x (WeilDeligneTheory.localArtinMap₂ x) := WeilDeligneTheory.F.phi_spec hc.lr x
  have hG := (WeilDeligneTheory.F.globalArtinMap_spec₂ hc.gr L).2.1 w P hP.1 hP.2
  refine ⟨fun g hg => ?_, fun g hg => ?_⟩
  · have hII : (g : G) ∈ WeilDeligneTheory.LocalInertiaGroup L P := ⟨hg, g.2⟩
    have hD : (g : G) ∈ x.D := WeilDeligneTheory.weilGroup_le_loc (WeilDeligneTheory.localInertiaGroup_le_weilGroup hII)
    obtain ⟨u, hu⟩ := WeilDeligneTheory.F.unit_surj hc.le hp (σ := ⟨g, hD⟩) hII
    have h0 : WeilDeligneTheory.F.od u = 0 := (WeilDeligneTheory.F.phi_deg hp hu).uniq (WeilDeligneTheory.isDeg_zero.2 hII)
    exact ⟨u, by rw [norm_eq_zpow_neg_order, h0]; simp, fun a ha => hG u a ⟨g, hD⟩ ha hu⟩
  · have hW : (g : G) ∈ x.W := WeilDeligneTheory.mem_weilGroup_of_isFrob hg
    have hD : (g : G) ∈ x.D := WeilDeligneTheory.weilGroup_le_loc hW
    obtain ⟨u, hu⟩ := WeilDeligneTheory.F.W_surj hc.le hp (g := ⟨g, hD⟩) hW
    have h1 : WeilDeligneTheory.F.od u = 1 := (WeilDeligneTheory.F.phi_deg hp hu).uniq (WeilDeligneTheory.frob_iff.1 hg)
    exact ⟨u, by rw [norm_eq_zpow_neg_order, h1, SymplecticTransfer.norm_unif, zpow_neg_one], fun a ha => hG u a ⟨g, hD⟩ ha hu⟩
end ArtinMapLocalIdele
end Classicality
end
end
section
namespace Classicality
theorem rayClassFieldExists_of_rayClassGroup (hG : RayClassGroupDefs.RayGrp) : T.RayClassFieldExists := RayClassFieldAssembly.rayClassFieldExists_of_localArtin hG ArtinMapLocalIdele.locArt_holds
end Classicality
end
section
open NumberField Topology Filter
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions WeilDeligneTheory WeilDeligneTheory.F
open AutomorphyLiftingStatement hiding Pl
noncomputable section
namespace Classicality
namespace OpenUnitBallSubgroup
variable {L : Fld} [NumberField L]

theorem norm_eq_one_of_near {v : Pl L} (x : Fv L v) (h : ‖x - 1‖ < 1) : ‖x‖ = 1 := by
  have e := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (x := x - 1) (y := 1)
    (by rw [norm_one]; exact h.ne)
  rwa [sub_add_cancel, norm_one, max_eq_right h.le] at e

def unitBallSubgroup (v : Pl L) (r : ℝ) (h0 : 0 < r) (h1 : r ≤ 1) : Subgroup (Fv L v)ˣ where
  carrier := {x | ‖(x : Fv L v) - 1‖ < r}
  one_mem' := by simpa using h0
  mul_mem' := by
    intro x y hx hy
    have nx := norm_eq_one_of_near (x : Fv L v) (lt_of_lt_of_le hx h1)
    have e : ((x * y : (Fv L v)ˣ) : Fv L v) - 1 = (x : Fv L v) * ((y : Fv L v) - 1) + ((x : Fv L v) - 1) := by
      push_cast; ring
    show ‖((x * y : (Fv L v)ˣ) : Fv L v) - 1‖ < r
    rw [e]
    refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ?_ hx)
    rw [norm_mul, nx, one_mul]; exact hy
  inv_mem' := by
    intro x hx
    have nx := norm_eq_one_of_near (x : Fv L v) (lt_of_lt_of_le hx h1)
    have x0 : (x : Fv L v) ≠ 0 := x.ne_zero
    have e : ((x⁻¹ : (Fv L v)ˣ) : Fv L v) - 1 = ((x : Fv L v))⁻¹ * (1 - (x : Fv L v)) := by
      rw [Units.val_inv_eq_inv_val]; field_simp
    show ‖((x⁻¹ : (Fv L v)ˣ) : Fv L v) - 1‖ < r
    rw [e, norm_mul, norm_inv, nx, inv_one, one_mul, norm_sub_rev]; exact hx

theorem isOpen_unitBallSubgroup (v : Pl L) (r : ℝ) (h0 : 0 < r) (h1 : r ≤ 1) :
    IsOpen ((unitBallSubgroup v r h0 h1 : Subgroup (Fv L v)ˣ) : Set (Fv L v)ˣ) :=
  show IsOpen {x : (Fv L v)ˣ | ‖(x : Fv L v) - 1‖ < r} from
    isOpen_lt ((Units.continuous_val.sub continuous_const).norm) continuous_const

end OpenUnitBallSubgroup
end Classicality
end
end
section
open NumberField Topology Filter IsDedekindDomain
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions WeilDeligneTheory WeilDeligneTheory.F
open AutomorphyLiftingStatement hiding Pl
noncomputable section
namespace Classicality
namespace IdeleUnitNeighbourhood
open OpenUnitBallSubgroup
variable {L : Fld} [NumberField L]

def rad (e : Pl L → ℕ) (v : Pl L) : ℝ := min (‖(SymplecticTransfer.unif v : Fv L v)‖ ^ e v) 1
theorem rad_pos (e : Pl L → ℕ) (v : Pl L) : 0 < rad e v :=
  lt_min (pow_pos (norm_pos_iff.2 (SymplecticTransfer.unif v).ne_zero) _) one_pos
theorem rad_le (e : Pl L → ℕ) (v : Pl L) : rad e v ≤ 1 := min_le_right _ _

def U0 (T : Finset (Pl L)) (e : Pl L → ℕ) : Subgroup (WeilDeligneTheory.IdeleGroup₄ L) where
  carrier := {a | (∀ v ∈ T, evI v a ∈ unitBallSubgroup v (rad e v) (rad_pos e v) (rad_le e v)) ∧ ∀ v, evI v a ∈ CompletionUnits v}
  one_mem' := ⟨fun v _ => by rw [map_one]; exact one_mem _, fun v => by rw [map_one]; exact one_mem _⟩
  mul_mem' := fun {a b} ha hb => ⟨fun v hv => by rw [map_mul]; exact mul_mem (ha.1 v hv) (hb.1 v hv),
    fun v => by rw [map_mul]; exact mul_mem (ha.2 v) (hb.2 v)⟩
  inv_mem' := fun {a} ha => ⟨fun v hv => by rw [map_inv]; exact inv_mem (ha.1 v hv),
    fun v => by rw [map_inv]; exact inv_mem (ha.2 v)⟩

theorem val_eq_one {v : Pl L} (x : (Fv L v)ˣ) (h1 : Valued.v (x : Fv L v) ≤ 1)
    (h2 : Valued.v ((x⁻¹ : (Fv L v)ˣ) : Fv L v) ≤ 1) : Valued.v (x : Fv L v) = 1 := by
  have p : 0 < Valued.v (x : Fv L v) := (Valuation.pos_iff _).2 x.ne_zero
  rw [Units.val_inv_eq_inv_val, map_inv₀] at h2
  exact le_antisymm h1 ((inv_le_one₀ p).1 h2)

theorem int_nhds : {a : WeilDeligneTheory.IdeleGroup₄ L | ∀ v, evI v a ∈ CompletionUnits v} ∈ 𝓝 (1 : WeilDeligneTheory.IdeleGroup₄ L) := by
  let I : Set (FiniteAdeleRing (𝓞 L) L) := {f | ∀ v, f.1 v ∈ v.adicCompletionIntegers L}
  have hI : IsOpen I := RestrictedProduct.isOpen_forall_mem (fun v => Valued.isOpen_valuationSubring _)
  let W : Set (WeilDeligneTheory.IdeleGroup₄ L) := {a | (a.2 : FiniteAdeleRing (𝓞 L) L) ∈ I ∧
    ((a.2⁻¹ : (FiniteAdeleRing (𝓞 L) L)ˣ) : FiniteAdeleRing (𝓞 L) L) ∈ I}
  have hW : IsOpen W := (hI.preimage (Units.continuous_val.comp continuous_snd)).inter
    (hI.preimage (Units.continuous_coe_inv.comp continuous_snd))
  refine Filter.mem_of_superset (hW.mem_nhds ⟨fun v => ?_, fun v => ?_⟩) ?_
  · exact one_mem (v.adicCompletionIntegers L)
  · exact one_mem (v.adicCompletionIntegers L)
  · rintro a ⟨h1, h2⟩ v
    rw [mem_completionUnits_iff_valued]
    refine val_eq_one _ ((HeightOneSpectrum.mem_adicCompletionIntegers _ _ _).1 (h1 v)) ?_
    have e : (((evI v a)⁻¹ : (Fv L v)ˣ) : Fv L v) = (a.2⁻¹ : (FiniteAdeleRing (𝓞 L) L)ˣ).1.1 v := by
      rw [← map_inv]; rfl
    rw [e]
    exact (HeightOneSpectrum.mem_adicCompletionIntegers _ _ _).1 (h2 v)

theorem U0_nhds (T : Finset (Pl L)) (e : Pl L → ℕ) : (U0 T e : Set (WeilDeligneTheory.IdeleGroup₄ L)) ∈ 𝓝 (1 : WeilDeligneTheory.IdeleGroup₄ L) := by
  have hA : ∀ᶠ a : WeilDeligneTheory.IdeleGroup₄ L in 𝓝 1, ∀ v ∈ T, evI v a ∈ unitBallSubgroup v (rad e v) (rad_pos e v) (rad_le e v) :=
    (eventually_all_finset T).2 fun v _ => ((continuous_ideleComponent₄ v).tendsto' 1 1 (map_one _)).eventually
      ((isOpen_unitBallSubgroup v (rad e v) (rad_pos e v) (rad_le e v)).mem_nhds
        (one_mem (unitBallSubgroup v (rad e v) (rad_pos e v) (rad_le e v))))
  filter_upwards [hA, int_nhds] with a h1 h2 using ⟨h1, h2⟩

end IdeleUnitNeighbourhood
end Classicality
end
end
section
open NumberField Topology Filter
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions WeilDeligneTheory WeilDeligneTheory.F
open AutomorphyLiftingStatement hiding Pl
noncomputable section
namespace Classicality
open OpenUnitBallSubgroup IdeleUnitNeighbourhood

theorem rayGrp_holds : Classicality.RayClassGroupDefs.RayGrp := by
  intro L _ _ T e
  let U : Subgroup (WeilDeligneTheory.IdeleGroup₄ L) := (WeilDeligneTheory.principalIdele₄ L).range ⊔ U0 T e
  have hU : IsOpen (U : Set (WeilDeligneTheory.IdeleGroup₄ L)) := Subgroup.isOpen_of_mem_nhds U (g := 1)
    (Filter.mem_of_superset (U0_nhds T e) fun a ha => Subgroup.mem_sup_right ha)
  refine ⟨U, hU, (ClassFieldsTheory.openSub L U hU).2.2.1 le_sup_left, le_sup_left, ?_, ?_⟩
  · intro w b a hw hb ha
    refine Subgroup.mem_sup_right ⟨fun v hv => ?_, fun v => ?_⟩
    · have n : v ≠ w := fun h => hw (h ▸ hv)
      rw [show evI v a = 1 from Units.ext (by rw [coe_ideleComponent₃, ha.2.2 v n]; rfl)]
      exact one_mem _
    · by_cases h : v = w
      · subst h
        rw [show evI v a = b from Units.ext (by rw [coe_ideleComponent₃, ha.2.1])]
        exact mem_completionUnits_iff_valued.2 ((LocalLanglandsCorrespondence.ch.n1 _).1 hb)
      · rw [show evI v a = 1 from Units.ext (by rw [coe_ideleComponent₃, ha.2.2 v h]; rfl)]
        exact one_mem _
  · intro a ha
    obtain ⟨_, ⟨γ, rfl⟩, u, hu, rfl⟩ := Subgroup.mem_sup.1 ha
    have ev : ∀ v, (WeilDeligneTheory.principalIdele₄ L γ * u).2.val v = algebraMap L (Fv L v) γ * (evI v u : Fv L v) := fun v => by
      rw [← coe_ideleComponent₃, map_mul, Units.val_mul, ideleComponent_principalIdele₂]; rfl
    refine ⟨γ, fun v hv => ?_, fun v hv => ?_⟩
    · have hb : ‖(evI v u : Fv L v) - 1‖ < rad e v := hu.1 v hv
      have nu : ‖(evI v u : Fv L v)‖ = 1 := norm_eq_one_of_near _ (lt_of_lt_of_le hb (rad_le e v))
      rw [ev, norm_mul (algebraMap L (Fv L v) γ), nu, mul_one]
      have : algebraMap L (Fv L v) γ - algebraMap L (Fv L v) γ * (evI v u : Fv L v) =
          algebraMap L (Fv L v) γ * (1 - (evI v u : Fv L v)) := by ring
      rw [this, norm_mul, norm_sub_rev, mul_comm]
      exact mul_le_mul_of_nonneg_right (hb.le.trans (min_le_left _ _)) (norm_nonneg _)
    · rw [ev, norm_mul, (LocalLanglandsCorrespondence.ch.n1 _).2 (mem_completionUnits_iff_valued.1 (hu.2 v)), mul_one]

end Classicality
end
end
section

open NumberField IsDedekindDomain
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions

noncomputable section
namespace Classicality
namespace UnitNormPowers
variable {L : Type} [Field L] [NumberField L]

theorem emb_eq (v : Pl L) (x : L) : algebraMap L (Fv L v) x = FinitePlace.embedding v x := rfl

theorem norm_unit (v : Pl L) (u : (𝓞 L)ˣ) : ‖algebraMap L (Fv L v) ((u : 𝓞 L) : L)‖ = 1 := by
  rw [emb_eq]
  exact (FinitePlace.norm_eq_one_iff_notMem L v (u : 𝓞 L)).2 fun h => v.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h u.isUnit)

theorem norm_mem_pow (v : Pl L) (a : 𝓞 L) (n : ℕ) (h : a ∈ v.asIdeal ^ n) :
    ‖algebraMap L (Fv L v) (a : L)‖ ≤ ‖(SymplecticTransfer.unif v : Fv L v)‖ ^ n := by
  rw [SymplecticTransfer.norm_unif, emb_eq, FinitePlace.norm_embedding_int]
  rw [← v.intValuation_le_pow_iff_mem] at h
  have h2 := WithZeroMulInt.toNNReal_strictMono (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal v) |>.monotone h
  refine (NNReal.coe_le_coe.2 h2).trans (le_of_eq ?_)
  rw [WithZeroMulInt.toNNReal_neg_apply _ WithZero.exp_ne_zero]
  simp only [show ∀ h, Multiplicative.toAdd (WithZero.unzero (x := WithZero.exp (-(n : ℤ))) h) = -(n : ℤ) from fun _ => rfl]
  simp [SymplecticTransfer.qv, zpow_neg]

end UnitNormPowers
end Classicality
end
end
