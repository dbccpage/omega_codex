import Gln.GaussianModel.SteinbergRankThree.Lamination.Diagonals.Division
import Gln.GaussianModel.SteinbergRankThree.Lamination.PoincareSeries.Lemmas
import Gln.GaussianModel.SteinbergRankThree.Lamination.Dimension.Main

noncomputable section

namespace SteinbergRankThree.Lam

open GaussianFoundations Maass RankTwoForms Half MeasureTheory Function Filter Topology
open scoped NNReal

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {ι : Type} [Fintype ι] [DecidableEq ι] {a b : ι} {ψ φ : Gt → ℝ}
  {ρ : σ → (ι → G) → (ι → Hs) → ℝ≥0}

theorem isOper_graph (a b : ι) (γ : GL (Fin 3) ℚ_[ℓ]) (t) : IsOper fun i : σ => taylorAlong (expo t i) b fun z : ι → Hs => γ • z a :=
  isOper_taylorAlong (𝕜 := ⊥) (.expo t) (by is_fn)

theorem isOper_point (a : ι) (y : Hs) (t) : IsOper fun i : σ => taylorAlong (expo t i) a fun _ : ι → Hs => y :=
  (isOper_taylorPoly (.expo t) y).onFactor (P := fun _ => Hs)

namespace Cuts

variable {L : Cuts K (ι → Hs) (ι → G)} {s : L.Fun}

theorem mem_graphKer : s ∈ L.graphKer a b ψ ↔
    ∀ δ t Z, MeasurableSet Z → (∀ g ∈ Z, t ≤ ψ (shift (g a) (g b) δ)) → L.graphJets a b Z δ t s = 0 := by simp [graphKer]

theorem mem_boxKer {F x A} : s ∈ L.boxKer F x A ↔ ∀ (Z : ι → Set G) (y : ι → Hs) (t : ι → ℝ), (∀ a ∈ F, OnCell (x a) (A a) (Z a) (y a) (t a)) →
    (F.map fun a => L.pointJets a (Z a) (y a) (t a)).prod s = 0 := by simp [boxKer]

theorem graphKer_anti (l : ψ ≤ φ) : L.graphKer a b φ ≤ L.graphKer a b ψ :=
  fun _ h => mem_graphKer.2 fun δ t Z m k => mem_graphKer.1 h δ t Z m fun g p => (k g p).trans (l _)

theorem full_graphKer (a b ψ) : Full (L.graphKer a b ψ) :=
  .iInf fun _ => .iInf fun _ => .iInf fun _ => .iInf fun _ => .iInf fun _ => .ker _

theorem full_boxKer (F x A) : Full (L.boxKer F x A) := .iInf fun _ => .iInf fun _ => .iInf fun _ => .iInf fun _ => .ker _

theorem Le.mem_graphKer (l : L.Le s fun i g z => ρ i g z * graphWeight a b ψ i g z) (w : IsWeight ρ) (n : a ≠ b) (h : IsEdge ψ) :
    s ∈ L.graphKer a b ψ := by
  refine Cuts.mem_graphKer.2 fun δ t Z m k => (only_app Z (isOper_graph ..) s).trans (Le.eq_zero ?_)
  refine (l.only m fun R => ?_).app (w.mul ((isWeight_gap a b (unitMat δ)).power (.expo t))) (isOper_graph ..) (.of_forall fun 𝕜 R ε _ => ?_)
  · filter_upwards [h.finite.eventually_all.2 fun r _ => eventually_imp_distrib_left.2 (scaledExponent_mono (σ := σ) (s := t) (t := r))] with i e g p z _
    grw [h.graphWeight_le a b i g z δ, pow_le_pow_right_of_le_one' (gap_le_one ..) (e _ ⟨_, rfl⟩ (k g p.1))]
  obtain ⟨R', e⟩ := exists_taylorAlong_eq_zero n (unitMat δ) R
  obtain ⟨c, l⟩ := (w.eventually_le R' L.bounded).exists
  refine ⟨R', l.mono fun i l g p f q z r => ?_⟩
  simp [e 𝕜 (size c i) (expo t i) f (Sec_mono le_rfl (fun z m => mul_le_mul' (l g (subset_closure p) z m) le_rfl) q) z r]

theorem exists_le_graphWeight (e : L.only .univ s = s) (m : s ∈ L.graphKer a b ψ) (n : a ≠ b) (h : IsEdge ψ) :
    ∃ c, L.Le s fun i g z => stair c i g z * graphWeight a b ψ i g z := by
  classical
  obtain ⟨B, l⟩ := exists_le e
  have w := (isMetric_stair (σ := σ) (H := ι → G) (P := ι → Hs) B).toIsWeight
  choose R' c k using h.exists_le_graphWeight (σ := σ) a b
  choose d u using fun R => (w.eventually_le (R' R) L.bounded).exists
  use fun R => d R + c R
  refine (transfer (α := Unit) (s := fun _ : Unit => s) (fun _ => .var ()) (fun _ => .var ()) (fun _ => w)
    (fun _ : Unit => (isMetric_stair fun R => d R + c R).toIsWeight.mul (h.isWeight_graphWeight a b)) (fun _ => l) (.of_forall fun 𝕜 => ?_)).elim
      fun s' p => (show s' () = s from p.2 ()) ▸ p.1 ()
  have M (δ t) : MeasurableSet {g : ι → G | t ≤ ψ (shift (g a) (g b) δ)} := measurableSet_le measurable_const (h.measurable.comp (measurable_shift a b δ))
  have N (δ t) := (((Models.var (L := L) ()).app (isOper_graph a b (unitMat δ) t)).only (M δ t)).null_over (𝕜 := 𝕜) (s := fun _ => s)
    (ρ := fun _ => stair B) (mem_graphKer.1 m δ t _ (M δ t) fun _ => id) (.of_forall fun i g f p => by
      split_ifs; exacts [(isLinear_taylorAlong (isGraph_smul n 𝕜 _).isFn _).isFn (p _), isFn_zero])
  filter_upwards [shadow_obeys .., eventually_countable_forall.2 fun δ => h.finite.eventually_all.2 fun t _ => N δ t] with x ⟨x₁, x₂, x₃⟩ N _ R r ε p
  choose t t₁ t₂ using fun δ => (σ.𝒰.eventually_exists_mem_iff (P := fun t i => ψ (shift (x.g i a) (x.g i b) δ) = t) h.finite).1
    (.of_forall fun i => ⟨_, ⟨_, rfl⟩, rfl⟩)
  obtain ⟨F, f⟩ := finite_graphs a b h.compact L.bounded R
  obtain ⟨g, -, g₁, g₂⟩ := exists_vanishing (fun δ => isGraph_smul n 𝕜 (unitMat δ)) (fun δ => .expo (t δ)) {δ ∈ F | t δ ≠ 0}
    (fun δ p ε q d => isCoprime_graphs n fun z e => by
      obtain ⟨i, u, v⟩ := ((t₂ δ).and (t₂ ε)).exists
      have := (le_add_self.trans le_sup_right).trans
        (h.sparse.shift _ _ (u.trans_ne (Finset.mem_filter.1 p).2) (v.trans_ne (Finset.mem_filter.1 q).2) d z)
      simp [e] at this)
    (fun i => ⟨_, mem_Fn.2 (x₂ i ())⟩)
    ⟨⟨𝕜, .of_forall (x₂ · ())⟩, fun R => (w.eventually_le R L.bounded).exists.imp fun t l => by
      filter_upwards [l, x₃ () R] with i l q z m using (q.2 z m).trans (l _ (subset_closure (x₁ i)) z m)⟩
    fun δ _ => (N δ _ (t₁ δ)).congr ((t₂ δ).mono fun i e => by simp [e])
  filter_upwards [g₁ R r, F.eventually_all.2 fun δ _ => t₂ δ,
    (Set.finite_Iic R).eventually_all.2 fun R _ => (k R).and ((u R).and ((x₃ () (R' R)).and (g₁ (R' R) (d R))))] with i g₁ t₂ q
  have o := mem_Fn.1 (g i).2
  refine ⟨fun _ => x.f i () - g i, fun _ => ⟨(x₂ i ()).sub o, fun z m => le_mul_of_one_le_of_le (by simpa using p.le) ?_⟩,
    fun _ _ z m => by simpa using g₁ z m⟩
  obtain ⟨k, u, v, q⟩ := q _ (level_le.2 m)
  have y := subset_closure (x₁ i)
  simp only [stair, size_add]
  refine k (x.g i) 𝕜 _ _ (sub_mem (Sec_mono le_rfl (u _ y) v) ⟨o, q⟩) z (level_le.1 le_rfl) fun δ p q => ?_
  have f := f _ y z m δ (subset_closure p) q
  rw [t₂ δ f] at p ⊢
  exact congrArg Subtype.val ((IsGraph.tay_eq_zero _).2 (g₂ δ (Finset.mem_filter.2 ⟨f, p⟩) i))

end Cuts

theorem Label.T_graphWeight (L : Label K (ι → Hs) (ι → Γ) (ι → G)) {j : Cocycle σ (ι → Hs) (ι → Γ)} (m : IsMetric ρ) (k : j.Keeps ρ) (n : a ≠ b)
    (h : IsEdge ψ) (e : IsNef fun i g z => ρ i g z * graphWeight a b ψ i g z) :
    L.T j (fun i g z => ρ i g z * graphWeight a b ψ i g z) = L.sections j ⊓ L.graphKer a b ψ := by
  refine le_antisymm (fun s p => ?_) fun s ⟨p, q⟩ => ?_
  · obtain ⟨p, t, l⟩ := (Label.mem_T e.toIsWeight).1 p
    simp only [← mul_assoc] at l
    exact ⟨p, l.mem_graphKer ((IsMetric.size t).mul m).toIsWeight n h⟩
  obtain ⟨c, l⟩ := Cuts.exists_le_graphWeight (Label.mem_sections.1 p).1 q n h
  refine Label.mem_T_of_le p e (k.mul_right (keeps_graphWeight a b ψ)) ((isMetric_stair c).div m) (l.mono fun R => ?_)
  filter_upwards [m.eventually_pos R L.bounded] with i p g q z r
  simp [← mul_assoc, (p g (subset_closure q) z r).ne']

namespace DisjointFramings

variable (T : DisjointFramings K ι) (n : a ≠ b) (h : IsEdge ψ) (l : ∀ u, graphCostWidth * ψ u ≤ (T a).w ⊓ (T b).w)
include n h l

theorem needs_graphWeight : Needs (fun a => (T a).w) (graphWeight (σ := σ) a b ψ) := by
  obtain ⟨_, ⟨u, rfl⟩, k⟩ := Set.exists_max_image _ id h.finite (Set.range_nonempty _)
  refine (h.needs (fun v => k _ ⟨v, rfl⟩) a b).mono fun c => ?_
  have := l u; have := (T c).pos
  simp only [Pi.add_apply, Pi.single_apply, id]; grind

theorem ideal_graphWeight : T.ideal (graphWeight a b ψ) = T.label.sections T.cocycle ⊓ T.label.graphKer a b ψ :=
  T.label.T_graphWeight (.pi fun _ => isMetric_metric _) (.pi fun _ => keeps_metric _) n h (T.needs_graphWeight n h l).3

theorem sub_ideal_graphWeight : T.source.sub (T.ideal (graphWeight a b ψ)) = T.source.sub (T.label.graphKer a b ψ) := by
  rw [T.ideal_graphWeight n h l, Label.Source.sub_sections_inf]

end DisjointFramings

end SteinbergRankThree.Lam
