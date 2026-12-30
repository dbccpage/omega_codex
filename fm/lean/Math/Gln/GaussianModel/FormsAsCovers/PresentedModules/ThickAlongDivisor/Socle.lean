import Gln.GaussianModel.FormsAsCovers.SheafTests.Complexes.Main
import Gln.GaussianModel.FormsAsCovers.SheafTests.DivisorAlgebra.IntersectionNumbers
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.NearlyRegularModules.Rounding

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Language.True
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large Filter FormsAsCovers.Tests Grand Grand.GradedComplexes HomologicalComplex
open FormsAsCovers.Tests.Cox (ob)

variable {G B S P R : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r n : ℕ} (𝔸 : Axes 𝒜 r)
  [Ring R] [BigLength R] (M : GrMod 𝒜 (ModuleCat.{0} R))

theorem exists_torsionFree : ∃ (N : _) (p : M ⟶ N), Epi p ∧ (∀ a, elen (N.obj a) ≤ ((𝔸.of R).obj M).hl a 0) ∧
    ∀ a, 𝔸.Good M a → 𝔸.Good N a ∧ elen (N.obj a) = elen (M.obj a) := by
  obtain ⟨L, f, tor, len⟩ : ∃ (L : _) (f : M ⟶ L), (𝔸.torsion R).isoModSerre f ∧ ∀ a, ((𝔸.of R).obj M).hl a 0 = elen (L.obj a) :=
    ⟨_, (singleObjHomologySelfIso (.up ℤ) 0 M).inv ≫ _, MorphismProperty.comp_mem _ _ _ (ObjectProperty.isoModSerre_of_isIso ..) (𝔸.isoMod_toCech _ 0),
      fun a => (cohomologyLength_Qh_obj ..).trans (objectLength_congr (𝔸.cechIso ((single _ _ 0).obj M) a 0))⟩
  have s := shortExact_cokernel (kernel.ι f)
  refine ⟨_, cokernel.π (kernel.ι f), inferInstance, fun a => ?_, fun a good => ?_⟩
  · rw [len]; exact objectLength_le_of_mono ((GrMod.eval 𝒜 _ a).map (Abelian.factorThruCoimage f))
  have null (j) : IsZero ((𝔸.ComplexHypercohomology R a j).obj ((single _ (.up ℤ) 0).obj (kernel f))) := 𝔸.isZero_H (fun n => by
    obtain rfl | ne := eq_or_ne n 0
    exacts [tor.1, ObjectProperty.prop_of_isZero _ (isZero_single_obj_X _ _ _ _ ne)]) a j
  have := (good_iff.1 good).1
  have z : IsZero ((kernel f).obj a) := .of_mono_eq_zero ((GrMod.eval 𝒜 _ a).map (kernel.ι f)) <| zero_of_comp_mono ((𝔸.toH₀ R a).app M) <| by
    rw [NatTrans.naturality, (null 0).eq_of_tgt ((𝔸.toH₀ R a).app _) 0, zero_comp]
  refine ⟨saturated₃ (s.map_of_exact (single _ (.up ℤ) 0)) (good_iff.2 ⟨z.isIso (null 0) _, fun j _ => null j⟩) good, ?_⟩
  exact (objectLength_congr (@asIso _ _ _ _ _ ((s.map_of_exact (GrMod.eval 𝒜 _ a)).isIso_g_iff.2 z))).symm

variable {𝔸 M}

theorem hl_toReal_le_norm_twist (E : 𝔸.Mod R) (a j) : (E.obj.hl a j).toReal ≤ ‖(Mods.tw a).obj E‖ := by
  refine ENNReal.toReal_mono ((Mods.tw a).obj E).2.ne ?_
  rw [esize_eq_esum_first]
  refine le_trans (le_trans ?_ (ENNReal.le_tsum j)) tsum_le_finiteSupportSum
  exact le_trans (by simp [cohomologyLength_twist₂]) (Finset.single_le_sum (f := fun n : ℕ => ((𝔸.twist R a).obj E.obj).hl (n • 𝔸.h) j) (by simp) (Finset.mem_range.2 r.succ_pos))

variable [Module ℝ G] [NeZero r] [Algebra ℚ R] (K : Cox 𝔸 P) (reg : RegularFrom 𝔸 n) {D k a : G}

omit [NeZero r] in
theorem nil_of_killed (p : 0 ≤ K.ord D) (z : ∀ a b, M.act a b (K.eqn D) = 0) : Nil (K.form D) ((𝔸.of R).obj M) :=
  Mods.nil_of_kills <| kills_id.2 <| Blur.Letters.sep_iff.1
    ((Blur.Letters.sepMod_iff (x := fun _ => (K.form D).cen) (y := fun _ => (K.form D).cen)).2 fun a b _ => (congrArg _ (ite_eq_left p)).trans (z a b)).of

omit [NeZero r] [Algebra ℚ R] [BigLength R] in
theorem killed_mono (p : 0 ≤ K.ord D) (l : K.ord D ≤ K.ord k) (z : ∀ a b, M.act a b (K.eqn D) = 0) (a b) : M.act a b (K.eqn k) = 0 := by
  rw [← sub_add_cancel k D, K.eqn_add (by simpa) p, ← M.act_comp (b := a + D) (by simpa using K.eqn_mem p), z, zero_comp]

theorem norm_twist_le {E : 𝔸.Mod R} (nil : Nil (K.form D) E.obj) (apart : K.ord k ⊓ K.ord D = 0) {c : ℝ} (one : 1 ≤ c) (p : c • 𝔸.h + (a + k) ∈ K.nef)
    (q : c • 𝔸.h - (a - k) ∈ K.nef) : ‖(Mods.tw a).obj E‖ ≤ (2 * c) ^ Cox.const r 0 * ‖E‖ := by
  have e : (ob E).twist k = ob E := Cox.twist_isoClass.trans (Cox.ob_eq_ob_iff_nonempty_iso.2 ⟨(Mods.avoids_of_nil (K.noZero apart) nil).iso.symm⟩)
  have i (a b) (w : a + k = b) : (Mods.tw b).obj E ≅ (Mods.tw a).obj E :=
    (Cox.ob_eq_ob_iff_nonempty_iso.1 (by rw [← Cox.twist_isoClass, ← Cox.twist_isoClass, ← w, ← Cox.IsomorphismClass.twist_twist, e])).some
  exact (FinPart.isNorm.iso (i a _ rfl)).ge.trans (K.mass_twist one p q (i a _ rfl ≪≫ i _ a (sub_add_cancel ..)))

theorem exists_poly [FineAxes 𝔸] (E : 𝔸.Mod R) (x) :
    ∃ V : PolyFun G, ∀ g, V g = (K.sheaves reg R).act x (fun M => (Cox.IsomorphismClass.out M).obj.chi 0) ((ob E).twist g) := by
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => exact ⟨0, by simp⟩
  | add _ _ a b => obtain ⟨⟨V, a⟩, W, b⟩ := And.intro a b; exact ⟨V + W, by simp [a, b]⟩
  | single u c =>
    refine ⟨c • .shift (K.deg u) (hilbert E), fun g => .trans ?_ (Sheaves.act_single ..).symm⟩
    show c * _ = c * (((ob E).twist g).twist (K.deg u)).out.obj.chi 0
    rw [Cox.IsomorphismClass.twist_twist, Cox.chi_twist_isoClass]
    exact congrArg _ (congrArg E.obj.chi (by first | exact add_comm .. | rfl))

end FormsAsCovers.Language.True
