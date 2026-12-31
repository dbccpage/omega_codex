import Gln.GaussianModel.SteinbergRankThree.Picard.WildClass.Trees.WideForest
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Product.TestIdeals.Main

noncomputable section

namespace SteinbergRankThree.Picard.Wild

open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms Half Lam Bundles Function Finset Filter
open scoped FinsetFamily

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {ι κ : Type} [Fintype ι]

variable [TatePeriod] (W : Framing K) (f : RealForm) {τ : Twist K} [τ.Sound] (deg : τ.HasDegree)

@[reducible] def bundleTestTree : TestTree K :=
  have := W.pos
  have : 0 < logCostWidthConstant := by simp [logCostWidthConstant]
  ⟨curveTestSystem W f deg, W, le_rfl, Curve.space_self, W.w / (2 * logCostWidthConstant), 2 * logCostWidthConstant * (1 + W.w / (2 * logCostWidthConstant)), by positivity, by positivity⟩

theorem roomy_bundleTestTree : (bundleTestTree W f deg).Roomy := ⟨(mul_div_cancel₀ _ (by simp [logCostWidthConstant]; positivity)).le, le_rfl⟩

namespace TestTree.Star.Tree

variable {W f deg} [Fintype κ] {X : (bundleTestTree W f deg).Star ι} (T : X.Tree κ) (s : κ → ℤˣ)

def curveEquiv : κ ≃ T.curves s := .ofBijective (fun j => ⟨(bundleTestTree W f deg).curve (T.copy j) (s j), by simp [curves]⟩)
  ⟨fun _ _ e => by_contra fun n => let ⟨x, m⟩ := W.sites_nonempty
    (T.apart n).ne_of_mem ⟨x, m, rfl⟩ ⟨x, m, rfl⟩ congr($e.1.emb ⟨x, m⟩), fun ⟨_, m⟩ => .imp (fun _ => Subtype.ext) (by simpa [curves] using m)⟩

@[simp] theorem sign_curveEquiv (j) : (T.curveEquiv s j).1.sign = s j := rfl

variable [DecidableEq ι] [DecidableEq κ]

@[reducible] def grove : Grove W (T.curves s) where
  A := Option (ι ⊕ κ)
  κ := ι ⊕ κ
  woods := T.woods
  T := T.framings
  wide := (T.roomy (roomy_bundleTestTree ..)).wide
  active := (T.curveEquiv s).symm.toEmbedding.trans (.trans .inr .some)
  eq_copy := (T.curveEquiv s).surjective.forall.2 fun j => by simp; rfl
  full
    | none, _ => X.root_top
    | some (.inl i), _ => X.leaf_top i
    | some (.inr j), n => (n ⟨T.curveEquiv s j, by simp⟩).elim

theorem active_curveEquiv (j) : (T.grove s).active (T.curveEquiv s j) = some (.inr j) := by simp

theorem number_eq_grove : T.number s = (T.grove s).number f τ {∅} - (T.grove s).number f τ (univ.image ({·})) := by
  have h := roomy_bundleTestTree W f deg
  have k (e) : T.woods.test T.framings {{e}} = T.segment e .univ := by
    rw [ThickGraphForest.test_single, prod_singleton, ← T.sub_logWeight e .univ, Set.indicator_univ]; rfl
  rw [← Grove.testNumber_eq, ← Grove.testNumber_eq]
  refine congrArg₂ (testNumber f τ _ · - testNumber f τ _ ·) ((T.woods.test_top _).trans T.space_eq).symm ?_
  simp only [ThickGraphForest.test_eq, sup_singleton] at k
  simp only [ThickGraphForest.test_eq, sup_image, comp_def, k, sup_univ_eq_iSup, iSup_sum, T.segment_inl h, T.segment_inr h _ .univ, Set.inter_univ]

end TestTree.Star.Tree

open Classical in
theorem lattices_bundleTestTree : (bundleTestTree W f deg).Lattices := by
  have h := roomy_bundleTestTree W f deg
  refine ⟨fun T s _ _ p q => ?_, fun T _ _ _ p q z => ?_, fun T j _ m => ?_⟩
  · obtain ⟨𝒮, ⟨_, p⟩, _, q⟩ := ((p.eventually h).and (q.eventually h)).exists
    exact ⟨{ T.grove s with κ := _, decκ := inferInstance, woods := T.cut 𝒮, wide := (T.roomy h).split _ _ _ }, _, _, p, q⟩
  · obtain ⟨𝒮, ⟨_, rfl⟩, ⟨_, rfl⟩, _, rfl⟩ := ((p.eventually h).and ((q.eventually h).and (z.eventually h))).exists
    have w : (T.cut 𝒮).Wide _ := (T.roomy h).split _ _ _
    simp only [← ThickGraphForest.test_union, ← w.test_sups, sups_union_right, le_rfl]
  · simpa only [T.segment_inr h j m, T.segment_inr h j m.compl, Set.sdiff_eq] using T.coprime h (.inr j) m

end SteinbergRankThree.Picard.Wild
