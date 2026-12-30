import Gln.GaussianModel.SteinbergForms.Frames.PolynomialRates.PolynomialWidth
import Gln.GaussianModel.SteinbergRankThree.Frames.PolynomialGrowth.Smoothing.PolynomialCells

namespace SteinbergForms
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology MeasureTheory Function Cell

variable {G : DimGroup} {t : Width} {ε : ℝ} {𝒦 : Set G}

theorem tendsto_conj_plateau (c : IsCompact 𝒦) {p : Cell G → Prop} (h : ∀ᶠ α in G.plateau t, p α) :
    ∀ᶠ α : Cell G in G.plateau t, ∀ g ∈ 𝒦, p ((g • α).about g⁻¹) :=
  eventually_plateau.2 <| (eventually_prod_principal_iff.1 ((SteinbergRankThree.Smooth.tendsto_conj_plateau c).eventually (eventually_plateau.1 h))).mono
    fun f h g m => by simpa only [cube_about, cube_translate, scale_about, scale_translate] using h g m

namespace Variety.Var
variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {P : Type} [MulAction G P] {S : Variety Ω G P} {ι : Type} [Finite ι] {v : S.Var}
  {B : Ω.Sub ι} {α : Cell G}

theorem acts_act_self {g : G} (s : α.supp ⊆ S.nhd) (s' : ((g • α).about g⁻¹).supp ⊆ S.nhd) (b : v.field B) :
    v.acts α (v.act g B) (v.act g B) = v.acts ((g • α).about g⁻¹) B B := by
  refine (eventually_const (f := v.fresh)).1 ?_
  filter_upwards [v.fresh_mem, v.fresh_fits s', v.fresh_dom b] with T m f a
  have e : (Scaling.inner g).app ((g • α).about g⁻¹) = α := by ext; simp
  have m' := v.translate_mem m g
  have f' : S.Fits (T.translate g) α := ⟨v.subset m', s, by simpa using f.wide⟩
  have n : v.const (T.space.pow ι) := Class.pow _ (v.const_space m)
  have j := v.emb_jets m f (v.act g).toPartialRankEmbedding (.inner g) m' (by rwa [e])
    (fun ψ => (v.act_K g m ψ).trans (by rw [T.K_smul, T.translate_K]; congr 1; ext; simp)) (fun c => (v.act_const g c).symm ▸ c) (v.dom_act · g) a
  rw [e] at j
  rw [v.acts_eq m f a a.2, v.acts_eq m' f' (v.dom_act a g) (v.dom_act a g).2, ← j,
    ← (v.act g).exc_apply_apply (Class.inf _ b (v.const_le n)) (v.field_jets m f a), PHom.map_inf _ b (v.const_le n)]
  exact congrArg₂ _ congr(exc (_ ⊓ $((v.act_const g n).symm)) _) (congrArg (T.unit * ·) (by simp))

private theorem cells {x : ℝ} (l : 2 ≤ x) (C : ℕ) : ∀ᶠ α in G.plateau fun _ => (x ^ C)⁻¹, S.IsCell α := S.plateau_isCell fun _ => by positivity

variable (v) in
def holder : Class Ω where
  Mem B := v.field B ∧ ∃ C ≠ 0, ∀ x ≥ (2 : ℝ), ∀ᶠ α in G.plateau fun _ => (x ^ (C : ℕ))⁻¹, v.acts α B B ≤ x⁻¹
  top := ⟨Class.top _, 1, one_ne_zero, fun x l => (cells l _).mono fun α e => by rw [v.acts_const_right e (Class.top _), excess_self₃]; positivity⟩
  inf {_ _ A B} := fun ⟨a, C, c, h⟩ ⟨b, D, d, k⟩ => ⟨Class.inf _ a b, 2 * D * C, by positivity, fun x l => by
    have big {n} (z : n ≠ 0) : 2 * x ≤ x ^ (2 * n) := le_trans (by nlinarith) (pow_le_pow_right₀ (m := 2) (by linarith) (by omega))
    have h := h (x ^ (2 * D)) (by linarith [big d])
    have k := k (x ^ (2 * C)) (by linarith [big c])
    rw [← pow_mul] at h k
    rw [mul_right_comm] at k
    filter_upwards [h, k, cells (S := S) l _] with α h k e
    grw [← big d, mul_inv] at h
    grw [← big c, mul_inv] at k
    linarith [v.acts_sup_add_inf e a b A B, v.acts_nonneg α (A ⊔ B) (A ⊔ B)]⟩
  map := fun ⟨a, C, c, h⟩ => ⟨Class.map _ a, C, c, fun x l => ((h x l).and (cells (S := S) l _)).mono fun α ⟨h, e⟩ => by
    rw [← v.acts_comap e (Class.map _ a)]; exact (v.acts_mono e (by in_class) a le_rfl (map_le_iff.1 le_rfl)).trans h⟩
  comap := fun ⟨a, C, c, h⟩ => ⟨Class.comap _ a, C, c, fun x l => ((h x l).and (cells (S := S) l _)).mono fun α ⟨h, e⟩ => by
    rw [v.acts_comap e a]; exact (v.acts_mono e a a (map_le_iff.2 le_rfl) le_rfl).trans h⟩

theorem holder_const (c : v.const B) : v.holder B :=
  ⟨v.const_le c, 1, one_ne_zero, fun x l => (cells l _).mono fun α e => by rw [v.acts_const_right e c, excess_self₃]; positivity⟩

theorem HasRates.mem_holder {A} (h : v.HasRates A) (a : v.field (A 1)) (g) : v.holder (perm g (A 1)) := by
  obtain ⟨C, h⟩ := h.holder
  obtain ⟨D, h, d⟩ := ((eventually_inv_pow h).and (eventually_ge_atTop (2 * G.m + 1))).exists
  obtain rfl | c := eq_or_ne C 0
  · refine ⟨v.field.perm_mem g a, 1, one_ne_zero, fun x l => eventually_plateau.2 ?_⟩
    filter_upwards [eventually_plateau.1 ((h x l).and (S.plateau_isCell (by simp)))] with f ⟨h, e⟩
    simp only [_root_.pow_zero, ← Pi.one_def, one_scale, _root_.pow_one] at h e ⊢
    have p : Width.Pos fun _ => x⁻¹ := fun _ => by positivity
    have k := v.area_mul_acts_mono e a ((scale_le_scale (s := fun _ => x⁻¹) (fun _ => inv_le_one_of_one_le₀ (by linarith)) _).trans (one_scale _).le) (A 1)
    have := e.pos
    grw [h, ← pow_le_pow_right₀ (by linarith) d] at k
    rw [v.acts_perm (e.scale p) a]
    exact le_of_mul_le_mul_left (k.trans_eq (by rw [area_scale p, G.vol_const]; ring)) (e.scale p).pos
  refine ⟨v.field.perm_mem g a, D * C, mul_ne_zero (by omega) c, fun x l => ?_⟩
  replace h := h x l
  rw [inv_pow, ← pow_mul] at h
  filter_upwards [h, cells (S := S) l _] with α h e
  grw [v.acts_perm e a, h, ← le_self_pow₀ (by linarith) (by omega)]

theorem exists_tiled_cell {α : Profile G} (q : t.Pos) (e : 0 < ε) (b : v.field B) (h : ∀ᶠ ψ in G.plateau t, v.acts ψ B B ≤ ε) (a : tsupport α ⊆ S.nhd)
    (p : 0 < α.area) (k : α.peak ≤ 1) (l : ∀ g, 0 < α g → dist (v.act g B) B ≤ ε) :
    ∃ E : Cell G, E.supp ⊆ S.nhd ∧ E.peak ≤ t ∧ 2⁻¹ ^ (2 * G.m + 3) * G.vol t * α.area ≤ E.area ∧ E.area * v.acts E B B ≤ E.area * (3 * ε) := by
  have big : ∀ᶠ f : Profile G in SteinbergRankThree.plateau G 1, 2⁻¹ ^ (2 * G.m + 1) * f.area ≤ (cube f).area := by
    filter_upwards [SteinbergRankThree.plateau_peak, SteinbergRankThree.tendsto_share_plateau.eventually_const_le (u := 2⁻¹) (by norm_num)] with f one half
    rw [le_div_iff₀ (measureReal_nonneg.lt_of_ne' fun z => by norm_num [z] at half)] at half
    grw [← (cube f).le_area (w := fun _ => 2⁻¹) (V := {g | f g = 1}) (by simp) fun u (m : f u = 1) => by norm_num [m], f.area_le, G.vol_const, ← half, one]
    exact le_of_eq (by ring)
  obtain ⟨V, n, h⟩ := SteinbergRankThree.Smooth.exists_plateau one_pos (big.and (eventually_plateau.1 (h.and ((S.plateau_isCell q).and (plateau_peak q)))))
  have w := (v.act.continuous b).tendsto' 1 B (v.act.one_apply b) (Metric.closedBall_mem_nhds B e)
  obtain ⟨N, φ, g, f, d, A, -⟩ := α.exists_tiles (inter_mem n w) (half_pos p)
  choose ψ y s r using fun i => h (φ i) (f i).1 (fun _ m => ((f i).2.1 m).1) (by simpa using (Divisor.peak_mono (f i).2.2).trans k)
  let χ i := (t • cube (ψ i)).about (g i)
  have s' (i) {u a} (m : (u, a) ∈ χ i) : (φ i).about (g i) u ≠ 0 := by
    have ⟨x, y⟩ := (mem_scale_cube q).1 (mem_about.1 m)
    rw [Divisor.about_group_apply]; exact s i (right_ne_zero_of_mul ((x 0).trans (y 0)).ne')
  have pos (i) {u} (m : (φ i).about (g i) u ≠ 0) : 0 < α u := (Divisor.apply_pos.2 m).trans_le ((f i).2.2 u)
  have d' : ((Finset.univ : Finset (Fin N)) : Set (Fin N)).PairwiseDisjoint χ := fun i _ j _ z =>
    Cell.disjoint_def.2 fun u _ x y => (Divisor.disjoint_def.1 (d z) u).elim (s' i x) (s' j y)
  have c (i) : (χ i).supp ⊆ S.nhd := ((supp_subset_iff (isClosed_tsupport α)).2 fun _ _ m => subset_tsupport _ (pos i (s' i m)).ne').trans a
  refine ⟨Finset.univ.sup χ, ?_, ?_, ?_, ?_⟩
  · exact Finset.sup_induction (p := fun E : Cell G => E.supp ⊆ S.nhd) (by simp) (fun _ p _ q => supp_sup_eq .. ▸ Set.union_subset p q) fun i _ => c i
  · exact Finset.sup_induction (p := fun E : Cell G => E.peak ≤ t) (by simp [q.le]) (fun _ a _ b => by simp [a, b]) fun i _ => by simp [χ, (y i).2.2.2]
  · have := G.vol_pos q
    simp only [area_finsetSup d', χ, Cell.area_about, area_scale q, ← Finset.mul_sum]
    grw [← Finset.sum_le_sum fun i _ => (y i).1, ← Finset.mul_sum, ← Finset.sum_le_sum fun i _ => r i, ← Finset.mul_sum, ← A]; exact le_of_eq (by ring)
  rw [v.area_mul_acts_sum (fun i _ => c i) d' b, area_finsetSup d', Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (Cell.area_nonneg _)
  have z := (y i).2.2.1
  have x := (abs_le.1 (v.abs_acts_sub_le ⟨c i, area_pos.1 (by simpa [χ] using z.pos)⟩ b b (v.act (g i) B) B)).1
  rw [v.acts_act z b (c i) b, dist_self] at x
  obtain ⟨u, m⟩ := DFunLike.ne_iff.1 (f i).1
  have l₁ : dist (v.act u B) B ≤ ε := ((f i).2.1 (subset_tsupport _ m)).2
  have l₂ := l (u * g i) (pos i (by simpa using m))
  rw [v.act.mul_apply _ _ b] at l₂
  rw [← (v.act (g i)).dist_eq (v.act.mem u b) b] at l₁
  linarith [(y i).2.1, dist_triangle_left (v.act (g i) B) B (v.act (g i) (v.act u B))]

end Variety.Var
end SteinbergForms
