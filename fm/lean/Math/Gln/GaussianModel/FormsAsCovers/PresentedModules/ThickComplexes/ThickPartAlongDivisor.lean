import Gln.GaussianModel.FormsAsCovers.PresentedModules.ThickComplexes.TwistColimit
import Gln.GaussianModel.FormsAsCovers.PresentedModules.ThickComplexes.Cuts
import Gln.GaussianModel.FormsAsCovers.PresentedModules.ThickComplexes.RegularSplitting

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace FormsAsCovers.Language.Thick
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large Filter Topology Grand.GradedComplexes FormsAsCovers.Tests FormsAsCovers.Tests.Mods Finset
open RamanujanBound.Descent (cone coneMap tri_cone)
open FormsAsCovers.Infinity

theorem frequently_le (f : ℝ → ℝ) : ∀ᶠ t in cocountable, ∀ c > f t, ∃ᶠ δ in 𝓝[>] 0, f (t - δ) < c := by
  filter_upwards [eventually_countable_forall.2 fun q : ℚ => frequently_colour fun t => f t < q] with t k c l
  obtain ⟨q, u, v⟩ := exists_rat_btwn l
  exact (nhdsGT_basis 0).frequently_iff.2 fun η p => (k q η p).imp fun _ e => ⟨e.1, (e.2.mpr u).trans v⟩

variable {G B S : Type} [AddCommGroup G] [Module ℝ G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r : ℕ}
  {𝔸 : Axes 𝒜 r} {R : Type} [Ring R] [BigLength R] {ξ : ℝ → Form 𝒜} {γ : G} (X : 𝔸.Mod R)

theorem hasSum_tw (a) : HasSum (fun j => ∑ n ∈ range (r + 1), (X.obj.hl (n • 𝔸.h + a) j).toReal) ‖(tw a).obj X‖ :=
  (exists_support ((tw a).obj X)).choose_spec.2.congr_fun fun _ => sum_congr rfl fun _ _ => congrArg _ (cohomologyLength_twist₂ ..).symm

def timesRank (y : Form 𝒜) (a : G) (j : ℤ) : ℝ := (hrank (X.obj.times y.cen y.g) a j).toReal

theorem timesRank_le (y a j) : timesRank X y a j ≤ (X.obj.hl a j).toReal ∧ timesRank X y a j ≤ (X.obj.hl (a + y.g) j).toReal :=
  ⟨ENNReal.toReal_mono (cohomologyLength_ne_top₂ X.2 _ _) (hrank_le_src ..), ENNReal.toReal_mono (cohomologyLength_ne_top₂ X.2 _ _) ((hrank_le_tgt ..).trans_eq (cohomologyLength_twist₂ ..))⟩

theorem homologyLength_restriction (y a j) : ((res y X).obj.hl a j).toReal =
    (X.obj.hl (a + y.g) j).toReal - timesRank X y a j + ((X.obj.hl a (j + 1)).toReal - timesRank X y a (j + 1)) := by
  let f : X ⟶ (tw y.g).obj X := ObjectProperty.homMk (X.obj.times y.cen y.g)
  rw [← cohomologyLength_twist₂]
  exact (congrArg _ (cohomologyLength_congr₂ (coneMap (isFin _).ι f) a j)).trans (homologyLength_cone_eq_sub_hrank f a j)

variable (A : Ample 𝔸)
include A

variable (R γ) in
theorem eventually_tw : ∀ᶠ t : ℝ in 𝓝 0, ∀ X : 𝔸.Mod R, ‖(tw (t • γ)).obj X‖ ≤ 2 ^ twistCostConstant r * ‖X‖ ∧ ‖X‖ ≤ 2 ^ twistCostConstant r * ‖(tw (t • γ)).obj X‖ := by
  obtain ⟨⟨p, u⟩, q, v⟩ := And.intro (A.absorbs γ) (A.absorbs (-γ))
  filter_upwards [((continuous_abs.tendsto (0 : ℝ)).mul_const (max p q)).eventually_le_const (u := 1) (by simp)] with t l X
  have nef (s : ℝ) (e : |s| = |t|) : 𝔸.h - s • γ ∈ A.nef := one_smul ℝ 𝔸.h ▸ A.mono (c := |t| * max p q) (by
    obtain rfl | rfl := eq_or_eq_neg_of_abs_eq e
    · convert A.nef.smul_mem (abs_nonneg t) (A.mono u (le_max_left p q)) using 1; module
    · convert A.nef.smul_mem (abs_nonneg t) (A.mono v (le_max_right p q)) using 1; module) l
  have k (s : ℝ) (e : |s| = |t|) (X : 𝔸.Mod R) : ‖(tw (s • γ)).obj X‖ ≤ 2 ^ twistCostConstant r * ‖X‖ := by
    simpa using norm_tw_le A le_rfl (M := X) (by simpa using nef (-s) (by simpa)) (by simpa using nef s e) (.refl _)
  exact ⟨k t rfl X, (FinPart.isNorm.iso (twAdd X rfl ≪≫ twZero X (by simp))).ge.trans (k (-t) (by simp) ((tw (t • γ)).obj X))⟩

namespace IsPowers
variable (h : IsPowers ξ γ)
include h

theorem thick_of_frequently (k : ∀ ε > 0, ∃ᶠ δ in 𝓝[>] 0, ‖res (ξ δ) X‖ ≤ 2 ^ twistCostConstant r * ε) : Thickness.Thick ξ X := by
  obtain ⟨η, p, b⟩ := Metric.eventually_nhds_iff.1 (eventually_tw R γ A)
  refine tendsto_order.2 ⟨fun _ l => .of_forall fun _ => l.trans_le (FinPart.norm_nonneg _), fun _ q => ?_⟩
  obtain ⟨ε, q, l⟩ := exists_pos_mul_lt q ((1 + 2 ^ twistCostConstant r) * 2 ^ twistCostConstant r)
  obtain ⟨δ, k, d₀, d₁⟩ := ((k ε q).and_eventually (Ioo_mem_nhdsGT p)).exists
  filter_upwards [Ioo_mem_nhdsGT d₀] with u ⟨u₀, u₁⟩
  have := hasSum_le (fun j => ?_) (exists_support (res (ξ u) X)).choose_spec.2
    ((exists_support (res (ξ δ) X)).choose_spec.2.add (hasSum_tw (res (ξ δ) X) ((u - δ) • γ)))
  · linear_combination this + l + (1 + 2 ^ twistCostConstant r) * k + (b (y := u - δ) (abs_lt.2 ⟨by linarith, by linarith⟩) (res (ξ δ) X)).1
  refine (sum_le_sum fun n _ => ?_).trans_eq sum_add_distrib
  generalize n • 𝔸.h = a
  have le (j) : timesRank X (ξ δ) a j ≤ timesRank X (ξ u) a j ∧ timesRank X (ξ δ) (a + (u - δ) • γ) j ≤ timesRank X (ξ u) a j := by
    obtain ⟨M, -, e⟩ := exists_module X.obj j
    constructor <;> refine ENNReal.toReal_mono (ne_top_of_le_ne_top (cohomologyLength_ne_top₂ X.2 a j) (hrank_le_src ..)) ?_ <;> rw [e, e, h.deg, h.deg]
    · exact (congrArg erank (h.act M (w := δ) (a := a) (b := a + u • γ) u₀.le (sub_nonneg.2 u₁.le))).ge.trans (imageLength_comp_le_left ..)
    rw [show a + (u - δ) • γ + δ • γ = a + u • γ by module]
    exact (congrArg erank (h.act M (w := δ) (a := a + (u - δ) • γ) (b := a) (sub_nonneg.2 u₁.le) u₀.le)).ge.trans (imageLength_comp_le_right ..)
  rw [homologyLength_restriction, homologyLength_restriction, homologyLength_restriction, show a + (u - δ) • γ + (ξ δ).g = a + (ξ u).g by rw [h.deg, h.deg]; module]
  linarith [(le j).2, (le (j + 1)).1, (timesRank_le X (ξ δ) a j).2, (timesRank_le X (ξ δ) (a + (u - δ) • γ) (j + 1)).1]

theorem thick_iff : Thickness.Thick ξ X ↔ ∀ a j, Tendsto (fun δ => timesRank X (ξ δ) (a - δ • γ) j) (𝓝[>] 0) (𝓝 (X.obj.hl a j).toReal) := by
  refine ⟨fun k a j => ?_, fun k => h.thick_of_frequently X A fun ε p => ?_⟩
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using (Tendsto.const_mul (2 ^ twistCostConstant r) (k.twist A a)).const_sub (X.obj.hl a j).toReal)
      tendsto_const_nhds ?_ (.of_forall fun δ => by simpa [h.deg] using (timesRank_le X (ξ δ) (a - δ • γ) j).2)
    filter_upwards [nhdsWithin_le_nhds ((continuous_neg.tendsto' (0 : ℝ) 0 neg_zero).eventually (eventually_tw R γ A))] with δ b
    have l := (single_le_sum (fun _ _ => ENNReal.toReal_nonneg) (mem_range.2 r.succ_pos)).trans
      (le_hasSum (hasSum_tw (res (ξ δ) X) (a - δ • γ)) j fun _ _ => by positivity)
    rw [zero_smul, zero_add, homologyLength_restriction, show a - δ • γ + (ξ δ).g = a by simp [h.deg]] at l
    have := (b ((tw a).obj (res (ξ δ) X))).1
    rw [FinPart.isNorm.iso (twAdd _ (c := a - δ • γ) (by module)), ← Thickness.norm_res_tw (ξ δ) a] at this
    linarith [(timesRank_le X (ξ δ) (a - δ • γ) (j + 1)).1]
  obtain ⟨t, b, f⟩ := (((eventually_tw R γ A).eventually_nhds.filter_mono ((inf_le_left : generic ≤ _).trans nhdsWithin_le_nhds)).and
    ((frequently_le fun t => ‖(tw (t • γ)).obj X‖).filter_mono inf_le_right)).exists
  obtain ⟨J, z, -⟩ := exists_support ((tw (t • γ)).obj X)
  have c := (tendsto_finsetSum J fun j _ => tendsto_finsetSum (range (r + 1)) fun n _ =>
    (k (n • 𝔸.h + t • γ) j).const_sub (X.obj.hl (n • 𝔸.h + t • γ) j).toReal).eventually_le_const (u := ε / 3) (by simpa)
  refine ((f _ (lt_add_of_pos_right _ (div_pos p three_pos))).and_eventually (c.and (nhdsWithin_le_nhds
    (((continuous_sub_left t).tendsto' 0 t (sub_zero t)).eventually b)))).mono fun δ ⟨f, c, b⟩ => (b _).2.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have s := hasSum_sum_of_ne_finset_zero (L := .unconditional ℤ) (s := J)
    (f := fun j => ∑ n ∈ range (r + 1), ((X.obj.hl (n • 𝔸.h + t • γ) j).toReal - timesRank X (ξ δ) (n • 𝔸.h + t • γ - δ • γ) j)) fun j i =>
      sum_eq_zero fun n m => sub_eq_zero.2 (le_antisymm ((congrArg _ ((cohomologyLength_twist₂ ..).symm.trans (z j i n m))).trans_le ENNReal.toReal_nonneg)
        (by simpa [h.deg] using (timesRank_le X (ξ δ) (n • 𝔸.h + t • γ - δ • γ) j).2))
  have := (hasSum_tw (res (ξ δ) X) ((t - δ) • γ)).unique <|
    (s.add ((Equiv.addRight (1 : ℤ)).hasSum_iff.2 (((hasSum_tw X ((t - δ) • γ)).sub (hasSum_tw X (t • γ))).add s))).congr_fun fun j => by
      simp only [homologyLength_restriction X]
      simp [h.deg, sub_smul, ← add_sub_assoc, sum_add_distrib]
  linarith

variable (R) in
theorem exists_part : ∃ F : 𝔸.Mod R → 𝔸.Mod R, (∀ {X Y Z}, IsExt X Y Z → IsExt (F X) (F Y) (F Z)) ∧ ∀ X, Thickness.Thick ξ (F X) ∧
    ‖F X‖ ≤ 4 ^ twistCostConstant r * ‖X‖ ∧ (∀ y, Kills y (𝟙 X.obj) → Kills y (𝟙 (F X).obj)) ∧ (Thickness.Thick ξ X → Nonempty (F X ≅ X)) := by
  obtain ⟨F, ext, k⟩ := h.exists_large R 𝔸
  choose kills u k using k
  have le (X : 𝔸.Mod R) (a j) : ∀ᶠ t : ℝ in cocountable, (F X.obj).hl (a + t • γ) j ≤ X.obj.hl (a + t • γ) j :=
    (frequently_le fun t => (X.obj.hl (a + t • γ) j).toReal).mono fun t f => le_of_forall_gt_imp_ge_of_dense fun c l => not_lt.1 fun m => by
      obtain ⟨δ, x, y, -⟩ := ((f c.toReal (ENNReal.toReal_strict_mono m.ne_top l)).and_eventually ((k _ _ j).2 c m)).exists
      exact x.not_ge (ENNReal.toReal_mono (cohomologyLength_ne_top₂ X.2 _ _) (by simpa only [sub_smul, add_sub_assoc] using y.le))
  choose t b le using fun X => (((eventually_tw R γ A).filter_mono ((inf_le_left : generic ≤ _).trans nhdsWithin_le_nhds)).and
    ((eventually_countable_forall.2 fun p : ℕ × ℤ => le X (p.1 • 𝔸.h) p.2).filter_mono inf_le_right)).exists
  have size (X : 𝔸.Mod R) : esize ((𝔸.twist R (t X • γ)).obj (F X.obj)) ≤ esize ((𝔸.twist R (t X • γ)).obj X.obj) := by
    rw [esize_eq_esum_first, esize_eq_esum_first]; exact finiteSupportSum_mono fun j => sum_le_sum fun n _ => by simpa only [cohomologyLength_twist₂] using le X (n, j)
  have fin (X : 𝔸.Mod R) : isFin _ (F X.obj) := isFin.of_iso ((tw (-(t X • γ))).obj ⟨_, (size X).trans_lt ((tw (t X • γ)).obj X).2⟩).2
    ((𝔸.twistAdd R _ _ 0 (add_neg_cancel _) ≪≫ 𝔸.twistZero R).app _)
  refine ⟨fun X => ⟨_, fin X⟩, fun e => FinPart.isExt_iff.2 (ext (FinPart.isExt_iff.1 e)), fun X => ⟨(h.thick_iff _ A).2 fun a j => ?_, ?_, kills _, fun x => ?_⟩⟩
  · exact (ENNReal.tendsto_toReal (cohomologyLength_ne_top₂ (fin X) a j)).comp <| tendsto_order.2 ⟨fun c l => ((k _ a j).2 c l).mono fun _ => And.right,
      fun c l => .of_forall fun δ => (hrank_le_tgt ..).trans_lt (by simpa [h.deg])⟩
  · have : ‖(tw (t X • γ)).obj ⟨_, fin X⟩‖ ≤ ‖(tw (t X • γ)).obj X‖ := ENNReal.toReal_mono (LT.lt.ne ((tw (t X • γ)).obj X).2) (size X)
    rw [show (4 : ℝ) = 2 * 2 by norm_num, mul_pow, mul_assoc]
    exact (b X _).2.trans (mul_le_mul_of_nonneg_left (this.trans (b X X).1) (by positivity))
  let f : (⟨_, fin X⟩ : 𝔸.Mod R) ⟶ X := ObjectProperty.homMk (u X.obj)
  have onto (a j) : (X.obj.hl a j).toReal ≤ (hrank f.hom a j).toReal := le_of_tendsto' (((h.thick_iff X A).1 x a j).comp tendsto_step) fun n =>
    ENNReal.toReal_mono (ne_top_of_le_ne_top (cohomologyLength_ne_top₂ X.2 a j) (hrank_le_tgt ..)) ((k _ a j).1 n)
  refine ⟨@asIso _ _ _ _ f ((tri_cone f).isIso_left.2 (FinPart.isNorm.isZero ((b X _).2.trans (mul_nonpos_of_nonneg_of_nonpos (by positivity)
    ((hasSum_tw _ _).nonpos fun j => sum_nonpos fun n _ => ?_)))))⟩
  rw [homologyLength_cone_eq_sub_hrank]
  exact add_nonpos (sub_nonpos.2 (onto ..)) (sub_nonpos.2 ((ENNReal.toReal_mono (cohomologyLength_ne_top₂ X.2 _ _) (le X (n, j + 1))).trans (onto ..)))

theorem exists_test (Z : Set (Form 𝒜)) {t : 𝔸.Mod R → ℝ} {c : ℝ} (p : 0 ≤ c) : letI On (X : 𝔸.Mod R) := ∀ y ∈ Z, Nil y X.obj
    (∀ {X Y W}, IsExt X Y W → Thickness.Thick ξ X ∧ On X → Thickness.Thick ξ Y ∧ On Y → Thickness.Thick ξ W ∧ On W → t Y = t X + t W) →
    (∀ X, Thickness.Thick ξ X ∧ On X → |t X| ≤ c * ‖X‖) → ∃ t' : 𝔸.Mod R → ℝ, (∀ {X Y W}, IsExt X Y W → On X → On Y → On W → t' Y = t' X + t' W) ∧
      ∀ X, On X → |t' X| ≤ c * (4 ^ twistCostConstant r * ‖X‖) ∧ (Thickness.Thick ξ X → t' X = t X) := fun add le => by
  obtain ⟨F, ext, k⟩ := h.exists_part R A
  have on {X : 𝔸.Mod R} (o : ∀ y ∈ Z, Nil y X.obj) : Thickness.Thick ξ (F X) ∧ ∀ y ∈ Z, Nil y (F X).obj :=
    ⟨(k X).1, fun y m => nil_iff.2 ((nil_iff.1 (o y m)).imp fun _ => (k X).2.2.1 _)⟩
  refine ⟨t ∘ F, fun e x y w => add (ext e) (on x) (on y) (on w), fun X o => ⟨(le _ (on o)).trans (mul_le_mul_of_nonneg_left (k X).2.1 p), fun x => ?_⟩⟩
  obtain ⟨O, z⟩ := HasZeroObject.zero (C := 𝔸.Mod R)
  have w : Thickness.Thick ξ O ∧ ∀ y ∈ Z, Nil y O.obj := ⟨Thickness.isTriClass_thick.zero z, fun y _ => (nilClass y).fin.zero z⟩
  have e : t O = 0 := by simpa [FinPart.isNorm.zero z] using le O w
  rw [add ((Cox.ext_zero_iff z).2 ((k X).2.2.2 x)) (on o) ⟨x, o⟩ w, e, add_zero]; rfl

end IsPowers
end FormsAsCovers.Language.Thick
