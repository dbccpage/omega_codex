import Gln.GaussianModel.SteinbergRankThree.GaussPoints.CellLists.NearlyGenericRanks
import Gln.GaussianModel.SteinbergRankThree.GaussPoints.PeriodicPointCount.NearlyConstantFactor
import Gln.GaussianModel.SteinbergRankThree.Surface.FatPointVanishing

noncomputable section
namespace SteinbergRankThree.Gauss.Lists
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Divisor Filter Topology Fibre RankTwoForms RankTwoForms.ValuedField

variable {F : Lin} [Tensor F]

theorem excMod_le_add {k : SubField F} {B : Fibre k} (w : B.Arc) {θ : ℝ} (p : 0 < θ) (X Y Y' : B.κ.Sub Unit) (Z) :
    excMod θ (w.j X) Z ≤ exc X (Y ⊔ Y') + (excMod θ (w.j Y) Z + excMod θ (w.j Y') Z) := by
  have a := red_le_excMod (w.j Y) (w.j Y') p
  simp only [excMod_eq_excess _ _ p] at a ⊢
  have : redMod θ (w.j Y) ⊔ redMod θ (w.j Y') = redMod θ (w.j (Y ⊔ Y')) := eq_of_le_of_rk_le
    (sup_le ((redMod θ).mono (w.j.mono le_sup_left)) ((redMod θ).mono (w.j.mono le_sup_right))) (by
      simp only [exc, ← w.trivial, red.rk_eq, (redMod θ).rk_eq] at a ⊢; linarith)
  grw [← excess_sup_le₂, this, ← w.j.excess_hom_eq, ← (redMod θ).excess_spec_le (w.j X), ← excess_triangle₄]

variable [Complete F] [IsRich F] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface F G P} (v : S.Var) {N A C N' A' C' R : F.Sub Unit} {ε ε' : ℝ}

def Slow : Class F where
  Mem A := v.field A ∧ ∀ ε > 0, ∀ᶠ α in thin G, ∀ᶠ T in v.fresh, T ∈ v.frames → S.Fits T α →
    exc (v.jets T α A) (T.mark v.pt α A) ≤ T.unit * α.area * ε
  top := ⟨Class.top _, fun ε e => .of_forall fun α => .of_forall fun T m f => by
    have := T.unit_pos; have := α.area_nonneg
    rw [v.jets_top m f, T.mark_top, excess_self₃]; positivity⟩
  inf := fun ⟨a, h⟩ ⟨b, k⟩ => ⟨Class.inf _ a b, fun ε e => by
    filter_upwards [h _ (half_pos e), k _ (half_pos e)] with α h k
    filter_upwards [h, k, v.fresh_dom a, v.fresh_dom b] with T h k a b m f
    grw [v.jets_inf m f a b, T.mark_inf _ _ a.2 b.2, excess_inf_inf, h m f, k m f]; linarith⟩
  map := fun ⟨a, h⟩ => ⟨Class.map _ a, fun ε e => (h ε e).mono fun α h => by
    filter_upwards [h, v.fresh_dom a] with T h a m f
    grw [v.jets_map m f a, T.mark_map _ _ a.2, excess_sup_right_le, excess_map_le₃, h m f]⟩
  comap := fun ⟨a, h⟩ => ⟨Class.comap _ a, fun ε e => (h ε e).mono fun α h => by
    filter_upwards [h, v.fresh_dom a] with T h a m f
    grw [v.jets_comap m f a, T.mark_comap _ _ a.2, excess_inf_right_le, excess_comap_le₄, h m f]⟩

variable {v}

theorem slow_const {ι : Type} [Finite ι] {X : F.Sub ι} (c : v.const X) : Slow v X :=
  ⟨v.const_le c, fun ε e => .of_forall fun α => (v.fresh_off X).mono fun T o m f => by
    have := T.unit_pos; have := α.area_nonneg
    rw [v.jets_const m f c o, excess_self₃]; positivity⟩

theorem slow_K {T₀ ψ} (m₀ : T₀ ∈ v.frames) (f₀ : S.Fits T₀ ψ) : Slow v (T₀.K v.pt ψ) := by
  refine ⟨v.field_K m₀ ψ, fun ε e => ?_⟩
  obtain ⟨δ, p, near⟩ := (T₀.eventually_K_lower ψ e).exists_gt
  filter_upwards [thin_inGraphs ψ p] with α i
  filter_upwards [v.fresh_disjoint T₀.countable, v.fresh_fits f₀.small] with T d g m f
  have := T.unit_pos; have := α.area_nonneg
  have l : T.D T₀ ψ ⊔ T.K v.pt α ≤ T.mark v.pt α (T₀.K v.pt (ψ.lower δ)) := by
    simp only [T.mark_eq, pow_unit]
    refine sup_le (le_inf ((T.D_le_box T₀ v.pt i).trans ?_) (by simp)) (by simp)
    exact sup_le (inf_le_left.trans le_sup_right) (inf_le_right.trans le_sup_left)
  grw [v.jets_K m f m₀ d g f₀, l, S.excess_mark₂ f _ (v.dom_K m₀ d _).2 (v.dom_K m₀ d _).2, excess_le_dist₂, near]

theorem slow (a : v.field A) : Slow v A := by
  refine ⟨a, fun ε e => ?_⟩
  obtain ⟨n, T, ψ, R, fits, c, near⟩ := v.exists_expr_fits a univ_mem (half_pos e)
  obtain ⟨b, h⟩ : Slow v (R.relImage (Frame.block T ψ v.pt)) :=
    Class.map _ (Class.inf _ (Class.comap _ (Class.pi _ fun i => slow_K (fits i).1 (fits i).2.1)) (slow_const c))
  filter_upwards [h _ (half_pos e)] with α h
  filter_upwards [h, v.fresh_dom a, v.fresh_dom b] with U h a b m f
  have := mul_le_mul_of_nonneg_left near.le (mul_nonneg U.unit_pos.le α.area_nonneg)
  rw [dist_eq_excess_add_excess] at this
  exact ((excess_triangle₄ ..).trans (add_le_add (v.excess_jets_jets m f a b).le ((excess_triangle₄ ..).trans (add_le_add (h m f) (S.excess_mark₂ f _ b.2 a.2).le)))).trans
    (by linarith)

variable [SmallTileData G]

variable (v N A C N' A' C' ε) in
def Below : Prop := ∀ᶠ t : Finset (Question v) in atTop, ∀ᶠ B in faithful v.const, ∀ y : B.Rat, Answers t y.type ⊤ → ∀ w : B.Arc, ∀ θ > 0,
  excMod θ (w.j (y.x C)) (w.x A) / exc N A ≤ excMod θ (w.j (y.x C')) (w.x A') / exc N' A' + ε

omit [IsRich F] in
theorem Below.trans {N₀ A₀ C₀} (h : Below v N A C N₀ A₀ C₀ ε) (k : Below v N₀ A₀ C₀ N' A' C' ε') : Below v N A C N' A' C' (ε + ε') := by
  filter_upwards [h, k] with t h k
  filter_upwards [h, k] with B h k y q w θ p
  linarith [h y q w θ p, k y q w θ p]

structure Marked (v : S.Var) (Z : Set Site) (N A C : F.Sub Unit) : Prop where
  const : v.const N
  lt : A < N
  field : v.field C
  on_N : On Z N
  on_A : On Z A
  on_C : On Z C

theorem excess_pos_of_lt (l : A < N) : 0 < exc N A := (exc_nonneg ..).lt_of_ne' (mt excess_eq_zero₂.1 l.not_ge)

theorem Marked.below {Z} (h : Marked v Z N A C) (k : Marked v Zᶜ N' A' C') (r : v.const R)
    (small : exc (N' ⊓ C) (R ⊔ N ⊓ C') + exc R (A ⊔ A') < ε * (exc N A * exc N' A')) : Below v N A C N' A' C' ε := by
  obtain ⟨η, e, small⟩ := exists_pos_add_of_lt' small
  filter_upwards [eventually_le_type (Class.inf _ (v.const_le h.const) k.field) r (sub_lt_self _ e)] with t keep
  filter_upwards [keep] with B keep y q w θ p
  have a := excess_pos_of_lt h.lt
  have a' := excess_pos_of_lt k.lt
  have product {Z N A C N' A' C'} (h : Marked v Z N A C) (k : Marked v Zᶜ N' A' C') :
      excMod θ (w.j (y.x (N ⊓ C'))) (w.x (A ⊔ A')) = exc N A * excMod θ (w.j (y.x C')) (w.x A') := by
    rw [y.x.map_inf_of_indep (On.indep_compl h.on_N k.on_C), w.x.map_sup_of_indep (On.indep_compl h.on_A k.on_A), w.j.map_inf, y.const h.const,
      ← w.const h.const, Count.excMod_product p (w.x.on h.on_N) (w.x.on h.on_A) (w.j.on (y.x.on k.on_C)) (w.x.on k.on_A) (w.x.mono h.lt.le),
      excess_of_ge₂ (w.x.mono h.lt.le), excess_of_ge₂ h.lt.le]
    simp
  have one := excMod_le_add w p (y.x (N' ⊓ C)) (y.x R) (y.x (N ⊓ C')) (w.x (A ⊔ A'))
  have two : excMod θ (w.j (y.x R)) (w.x (A ⊔ A')) ≤ exc R (A ⊔ A') := by
    grw [y.const r, ← w.const r, reducedExcess_le_excess _ _ p, w.x.excess_spec_le]
  have three : exc (y.x (N' ⊓ C)) (y.x R ⊔ y.x (N ⊓ C')) ≤ exc (N' ⊓ C) (R ⊔ N ⊓ C') + η := by
    have keep : _ ≤ exc (B.c R) (y.x _) := keep y.toPt q
    have := rk_mono (show y.x (N' ⊓ C) ⊔ (y.x R ⊔ y.x (N ⊓ C')) ≤ y.x (N' ⊓ C ⊔ (R ⊔ N ⊓ C')) from
      sup_le (y.x.mono le_sup_left) (sup_le (y.x.mono (le_sup_left.trans le_sup_right)) (y.x.mono (le_sup_right.trans le_sup_right))))
    simp only [exc, ← y.const r, y.x.rk_eq] at keep this ⊢; linarith
  have four := product k ((compl_compl Z).symm ▸ h)
  rw [sup_comm] at four; rw [product h k, four] at one
  field_simp; linarith

omit [IsRich F] in
theorem marked_K {T α Z} (m : T ∈ v.frames) (f : S.Fits T α) (z : α ≠ 0) (l : T.sites ⊆ Z) (ψ) : Marked v Z T.space (T.K v.pt α) (T.K v.pt ψ) :=
  ⟨v.const_space m, lt_of_le_not_ge (by simp) fun l => (mul_pos T.unit_pos (area_pos.2 z)).ne' (S.exc_K f v.pt ▸ excess_eq_zero₂.2 l), v.field_K m ψ,
    On.mono T.on_space l, On.mono (T.on_K ..) l, On.mono (T.on_K ..) l⟩

variable {E φ α₀ β : Profile G}

theorem below_wide (h : v.Vanishes E C A') (s : tsupport E ⊆ S.nhd) (n : v.const N) (a : v.field A) (c : v.field C) (lt : A < N) (l : C ≤ N)
    (near : exc A' A < ε * exc N A) : ∀ᶠ α in thin G, ∀ᶠ T in v.fresh, Below v N A C T.space (T.K v.pt α) (T.K v.pt E) ε := by
  obtain ⟨η, e, near⟩ := exists_pos_add_of_lt' near
  obtain ⟨Z, countable, on⟩ := exists_on_family (ι := fun _ => Unit) ![N, A, C]
  obtain ⟨D, w, span⟩ := v.exc_jets_sections_le s
  filter_upwards [(slow a).2 (η / 4) (by positivity), thin_support S.nhd_mem, thin_ne_zero] with α slow small z
  have area := area_pos.2 z
  have := E.area_nonneg
  obtain ⟨δ, p, tiny⟩ := exists_pos_mul_lt (show 0 < α.area * (η / 4) by positivity) (E.area + α.area)
  obtain ⟨B, b, d⟩ := v.exists_boundedDeficitClass_dist_lt h.field p
  obtain ⟨b, D', deficit⟩ : v.BoundedDeficitClass (N ⊓ B) := Class.inf _ (v.boundedDeficitClass_const n) b
  replace h := ((v.vanishes_of_le n (v.const_le n) le_rfl).inf h).mono le_rfl (le_inf l le_rfl) le_rfl (Class.inf _ (v.const_le n) h.field)
  filter_upwards [slow, v.fresh_mem, v.fresh_fits small, v.fresh_fits s, v.fresh_disjoint countable, v.fresh_dom b, v.fresh_dom h.field, v.fresh_dom a,
    v.fresh_off N, v.fresh_wide w, v.fresh_wide (|D| * D' / (α.area * (η / 4)))] with T slow m f g off b a' a o wide wider
  have u := T.unit_pos
  refine Marked.below (Z := Z) ⟨n, lt, c, on 0, on 1, on 2⟩ (marked_K m f z off.subset_compl_right E) (v.const_Γ T (N ⊓ B)) ?_
  replace deficit : D * v.deficit T (N ⊓ B) ≤ α.area * (η / 4) := by
    have := v.deficit_nonneg m b
    grw [le_abs_self D, deficit T m b.2, ← mul_div_assoc]; exact (div_le_comm₀ (by positivity) T.width_pos).1 wider
  have one : exc (T.space ⊓ C) (v.Γ T (N ⊓ B) ⊔ N ⊓ T.K v.pt E) ≤ T.unit * (E.area * δ + α.area * (η / 4)) := by
    have inside : v.Γ T (N ⊓ B) ≤ N := (v.Γ_mono T inf_le_left).trans ((v.Γ_const m n o).le.trans inf_le_left)
    have jets := h.le_jets m g a'.2
    have span := span T m wide b
    simp only [pow_unit] at jets span
    rw [inf_comm N (T.K ..), ← sup_inf_assoc_of_le _ inside, Jets.excess_inf_of_le₈ (inf_le_right.trans l), inf_comm]
    grw [jets, excess_triangle₄ _ (v.jets T E (N ⊓ B)), span, v.excess_jets_jets m g a' b, excess_inf_inf, excess_self₃, excess_le_dist₂, d, ← deficit]; linarith
  have two : exc (v.Γ T (N ⊓ B)) (A ⊔ T.K v.pt α) ≤ T.unit * α.area * (δ + exc A' A + η / 4) := by
    have := T.excess_mark_right (x := v.pt) (E := α) (A := A) (v.Γ_le T (N ⊓ B))
    rw [pow_unit] at this
    grw [← this, v.Γ_le_jets m f b, excess_triangle₄ _ (v.jets T α A), slow m f, v.excess_jets_jets m f b a, inf_le_right (a := N), excess_triangle₄ B A',
      excess_le_dist₂ B, dist_comm, d]; linarith
  rw [S.exc_K f]
  linarith [mul_lt_mul_of_pos_left tiny u, congrArg (T.unit * α.area * ·) near, show 0 < T.unit * α.area * η by positivity]

theorem below_of_vanishes {T₀} (h : v.Vanishes E C A') (s : tsupport E ⊆ S.nhd) (n : v.const N) (a : v.field A) (c : v.field C) (lt : A < N) (l : C ≤ N)
    (near : exc A' A < ε * exc N A) (e : 0 < ε') (m₀ : T₀ ∈ v.frames) (f : S.Fits T₀ φ) (g : S.Fits T₀ β) (margin : Margin β φ E) (i : α₀.Inside β.star)
    (f₀ : S.Fits T₀ α₀) (z : α₀ ≠ 0) : Below v N A C T₀.space (T₀.K v.pt α₀) (T₀.K v.pt φ) (ε + ε') := by
  have graphs : ∀ᶠ α in thin G, InGraphs β.star α α₀ := i.inGraphs
  obtain ⟨α, below, graphs, small, z'⟩ := ((below_wide h s n a c lt l near).and (graphs.and ((thin_support S.nhd_mem).and thin_ne_zero))).exists
  obtain ⟨T, below, m, d, f', g'⟩ := (below.and (v.fresh_mem.and ((v.fresh_disjoint T₀.countable).and
    ((v.fresh_fits small).and (v.fresh_fits g.small))))).exists
  have one := marked_K m f' z' subset_rfl E
  have two := marked_K m₀ f₀ z d.subset_compl_left φ
  refine below.trans (one.below two (v.const_D m₀ m d.symm g g') ?_)
  have box : T₀.D T β ≤ T.K v.pt α ⊔ T₀.K v.pt α₀ :=
    (T₀.D_le_box T v.pt (inGraphs_star.1 graphs)).trans (sup_le (inf_le_left.trans le_sup_right) (inf_le_right.trans le_sup_left))
  have mul := S.le_D_sup (A := 0) (B := E) g g' d.symm f v.pt (margin_mono margin le_rfl (le_def.2 fun g => by simp [φ.nonneg]) le_rfl)
  rw [T₀.K_zero, inf_comm _ T.space] at mul
  rw [excess_eq_zero₂.2 box, excess_eq_zero₂.2 mul, add_zero]
  exact mul_pos e (mul_pos (excess_pos_of_lt one.lt) (excess_pos_of_lt two.lt))

end SteinbergRankThree.Gauss.Lists
