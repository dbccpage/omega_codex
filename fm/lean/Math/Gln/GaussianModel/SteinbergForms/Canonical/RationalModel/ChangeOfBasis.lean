import Gln.GaussianModel.SteinbergForms.Canonical.RationalModel.MonomialGeneration
import Gln.GaussianModel.RankTwo.SecondReduction.Series.Sheaves.SubmodulesOverSubfield

noncomputable section

namespace SteinbergForms.Canonical.Model

open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField RankTwoForms.Integers Filling Lin.Sub
open SteinbergRankThree (Bop)

variable {K : Lin} [Tensor K] [ValuedField K] {k : SubField K} {ι κ μ : Type} [Finite ι] [Finite κ] [Finite μ]

theorem exists_relComp {R : K.Sub (κ ⊕ μ)} {E X} (i : GraphIso R ⊥ E ⊥ X) {f : K.Map ι κ} (l : f.range ≤ E) : ∃ g : K.Map ι μ, g.graph = R.relComp f.graph :=
  ⟨_, Lin.Map.graph_ofGraph _ (top_le_iff.1 fun x _ => mem_map_fst.2 (by simpa using mem_map_fst.1 (i.source.ge (l (Lin.Map.mem_image.2 ⟨x, trivial, rfl⟩)))))
    (by rw [← relImage_bot, relImage_relComp, relImage_bot, f.graph_functional, relImage_bot]; exact i.slack)⟩

theorem exists_factor (v : IsValued k) {f : K.Map ι κ} (r : k f.graph) (int : f.act (ball 0) ≤ ball 0) (l : rk f.range ≤ Nat.card μ) :
    ∃ (a : K.Map ι μ) (b : K.Map μ κ), k a.graph ∧ k b.graph ∧ a.act (ball 0) ≤ ball 0 ∧ b.act (ball 0) ≤ ball 0 ∧ b.comp a = f := by
  obtain ⟨E, e, -, -, eq⟩ := v.rich_valuedSubfield.exists_between (ι := μ) (t := rk f.range) k.bot k.top bot_le (by simpa using rk_nonneg _) (by simpa using l)
  obtain ⟨R, m, i, onto⟩ := v.exists_iso (X := f.range) (k.relImage r k.top) e eq
  obtain ⟨C, c, compl⟩ := v.exists_compl e
  obtain ⟨a, ea⟩ := exists_relComp i.symm le_rfl
  obtain ⟨b, eb⟩ := exists_relComp (f := projAlong (isCompl_of_red compl)) i (by simp [image_projAlong])
  refine ⟨a, b, ea ▸ k.relComp (k.relSymm m) r, eb ▸ k.relComp m (hasMap_projAlong (P := k.toClass) _ e c), ?_, ?_, Lin.Map.ext fun x => ?_⟩
  · have : f.act (ball 0) ≤ lat f.range := le_lat_iff.2 ⟨by simp, int⟩
    grw [act_eq_relImage, ea, Hom.map_relComp, relImage_relComp, ← act_eq_relImage, this, ← onto]
    intro x m
    obtain ⟨y, ⟨z, b, p⟩, q⟩ : ∃ y, (∃ z ∈ ball 0, (sub R).Rel z y) ∧ (sub R).Rel x y := by simpa using m
    have : z - x ∈ (sub R).comap .inl := by simpa [← relPreimage_bot] using p.sub q
    rwa [← show z = x by simpa [← Hom.map_comap, i.kernel, sub_eq_zero, -mem_comap] using this]
  · grw [act_eq_relImage, eb, Hom.map_relComp, relImage_relComp, ← act_eq_relImage, act_projAlong _ ?_, inf_le_left, onto, lat_le_ball]
    simpa [(isCompl_of_red compl).sup_eq_top, lat, inf_comm] using (lat_sup (red_sup_of_disjoint' compl.disjoint)).symm
  have y : R.Rel (a x) (f x) := by simpa [ea] using (a.rel_graph (x := x)).2 rfl
  exact b.rel_graph.1 (by simpa [eb, (projAlong_eq_self _).2 (i.source.le (mem_map_fst.2 ⟨_, y⟩))])

theorem exists_factor_off (v : IsValued k) {f : K.Map ι κ} (r : k f.graph) (int : f.act (ball 0) ≤ ball 0) (l : rk f.range ≤ Nat.card μ) {U : Set Site}
    (c : U.Countable) (o : On Uᶜ f.graph) : ∃ (a : K.Map ι μ) (b : K.Map μ κ), (k a.graph ∧ a.act (ball 0) ≤ ball 0 ∧ On Uᶜ a.graph) ∧
      (k b.graph ∧ b.act (ball 0) ≤ ball 0 ∧ On Uᶜ b.graph) ∧ b.comp a = f := by
  obtain ⟨a, b, ra, rb, ia, ib, e⟩ := exists_factor v r int l
  obtain ⟨⟨S, s, x⟩, ⟨T, t, y⟩, V, le, v, o⟩ := And.intro (exists_on a.graph) (And.intro (exists_on b.graph) (On.exists_countable o))
  obtain ⟨g, fix, d⟩ := exists_perm_disjoint v (s.union t) c (by sites)
  have move {ι κ : Type} [Finite ι] [Finite κ] {a : K.Map ι κ} (r : k a.graph) (i : a.act (ball 0) ≤ ball 0) (o : On (S ∪ T) a.graph) :
      k ((perm g).onMap a).graph ∧ ((perm g).onMap a).act (ball 0) ≤ ball 0 ∧ On Uᶜ ((perm g).onMap a).graph := by
    rw [← Hom.map_graph, ← move_ball g, ← move_act]; exact ⟨k.perm_mem g r, move_le_ball.2 i, On.compl (On.image o g) d⟩
  exact ⟨_, _, move ra ia (On.inl x), move rb ib (On.inr y), Lin.Map.graph_injective (by simpa [← e, Lin.Map.graph_comp] using On.fixed o fix)⟩

variable [SteinbergRankThree.Datum] {n : ℕ} [NeZero n] {Y : Fibre n K} {R : Rationals Y} {S T : Set Site} {rel : ∀ D, K.Sub (Fin (Y.dim D))}

theorem Rationals.HasBases.exists_basis (b : R.HasBases k) (v : IsValued k) (spans : R.Spans T fun w => rel (wt n w)) {A : Set (Y.Pt → Bop K)} (c : A.Countable)
    (m : ∀ f ∈ A, f ∈ R.ring ∧ f ∈ Y.ring ∧ Off Y.sites f) (s : S.Countable) (d : Disjoint Y.sites S) {I : Type} [Countable I] {w : I → RationalModelWeight} (pos : ∀ i k, 0 < w i k)
    {D : I → Filling.Divisor n} (e : ∀ i, D i = wt n (w i)) : ∃ g h : ∀ i, K.Map (Fin (Y.dim (D i))) (Fin (Y.dim (D i))), ∀ i,
      (∀ f ∈ [g i, h i], f.act (ball 0) ≤ ball 0 ∧ On Sᶜ f.graph) ∧ (h i).comp (g i) = Y.act _ _ 1 ∧ k ((g i).image (rel _)) ∧
        ∀ j, w i ≤ w j → ∀ f ∈ A, Y.Integral (D j - D i) f → k (((g j).comp (Y.act _ _ f)).comp (h i)).graph := by
  obtain rfl := funext e
  choose N u x lo hi form near using fun i (t : ℕ) => spans (w i) (pos i) _ (Nat.one_div_pos_of_nat (n := t)) ∅ Set.countable_empty (by simp)
  let B := insert 1 A ∪ ⋃ i, ⋃ t, Set.range (x i t)
  have cB : B.Countable := (c.insert _).union (by simp [Set.countable_range])
  have mB : ∀ f ∈ B, f ∈ R.ring ∧ f ∈ Y.ring ∧ Off Y.sites f := by
    rintro f ((rfl | h) | ⟨_, ⟨i, rfl⟩, _, ⟨t, rfl⟩, j, rfl⟩)
    exacts [⟨one_mem _, one_mem _, .one⟩, m f h, ⟨(form i t j).1, ⟨_, (form i t j).2.1.mem⟩, by simpa using (form i t j).2.2.1⟩]
  have := cB.to_subtype
  obtain ⟨U, cU, on⟩ := Y.exists_sites fun f : B => (mB f f.2).2.1
  have cU := (cU.mono (Set.sdiff_subset (t := Y.sites))).union s
  obtain ⟨dim, g, h, all⟩ := b B _ cB (mB · · |>.1) cU (Set.disjoint_sdiff_right.union_right d) fun f m y => On.inl (On.inter (on ⟨f, m⟩ y) ((mB f m).2.2 y))
  choose ig ih og oh inv rat using all
  have one {D E f} (a : Y.Acts D E f) z : Y.act E E 1 (Y.act D E f z) = Y.act D E f z ∧ Y.act D E f (Y.act D D 1 z) = Y.act D E f z := by
    simp only [← Lin.Map.comp_apply, ← Y.act_mul (Frames.Acts.one le_rfl).mem a.mem .one a.off, ← Y.act_mul a.mem (Frames.Acts.one le_rfl).mem a.off .one, mul_one, one_mul, and_self]
  have back v p z : h v (g v z) = Y.act _ _ 1 z := congr($(inv v p) z)
  choose a b ha hb ab using fun i => exists_factor_off (f := ((g _).comp (Y.act _ _ 1)).comp (h (w i))) (μ := Fin (Y.dim (wt n (w i)))) v
    (rat _ (pos i) _ le_rfl 1 (by simp [B]) (by simpa using .one)) (by simp only [← inv _ (pos i), act_comp]; grw [ih _ (pos i), ig _ (pos i), ih _ (pos i), ig _ (pos i)])
    (by grw [Lin.Map.range, Lin.Map.image_comp, Lin.Map.rk_image_le, rk_le_card]) cU
    (inv _ (pos i) ▸ Class.HasMap.comp (.comp (og _ (pos i)) (.comp (oh _ (pos i)) (og _ (pos i)))) (oh _ (pos i)))
  replace ab i z : b i (a i z) = g _ (Y.act _ _ 1 (h _ z)) := congr($(ab i) z)
  refine ⟨fun i => (a i).comp (g _), fun i => (h _).comp (b i), fun i => ⟨?_, Lin.Map.ext fun z => by simp [ab, back _ (pos i), one (.one le_rfl)], ?_, fun j l f m int =>
    by simpa only [Lin.Map.comp_assoc] using! Class.HasMap.comp (P := k.toClass) (.comp (ha j).1 (rat _ (pos i) _ l f (by simp [B, m]) int)) (hb i).1⟩⟩
  · simp only [List.forall_mem_cons, act_comp]
    exact ⟨⟨by grw [ig _ (pos i), (ha i).2.1], On.mono (Class.HasMap.comp (ha i).2.2 (og _ (pos i))) (by simp)⟩,
      ⟨by grw [(hb i).2.1, ih _ (pos i)], On.mono (Class.HasMap.comp (oh _ (pos i)) (hb i).2.2) (by simp)⟩, by simp⟩
  rw [Lin.Map.image_comp]
  refine k.relImage (ha i).1 (((k.closed _).preimage (g _).continuous_image).closure_subset (Metric.mem_closure_iff.2 fun ε p => ?_))
  obtain ⟨t, small⟩ := exists_nat_one_div_lt p
  have le := Finset.sup_le fun j (_ : j ∈ Finset.univ) => (form i t j).2.2.2 _ (hi i t)
  refine ⟨_, Finset.sup_induction (by simpa using k.bot) (fun _ x _ y => by simpa [Lin.Map.image_sup] using k.toClass.sup x y) fun j _ => ?_,
    ((dist_comm ..).trans ((dist_of_le le).trans (excess_of_ge₂ le).symm)).trans_lt ((near i t).trans_lt small)⟩
  have p k : 0 < (w i - u i t) k := sub_pos.2 (hi i t k)
  have int : Y.Integral (wt n (w i) - wt n (w i - u i t)) (x i t j) := by simpa using (form i t j).2.1
  have mem : x i t j ∈ B := .inr (Set.mem_iUnion₂.2 ⟨i, t, j, rfl⟩)
  show k _
  convert k.relImage (rat _ p _ (sub_le_self _ (lo i t)) _ mem int) k.top using 1
  ext z; simp only [Lin.Map.mem_image, mem_relImage, Lin.Map.rel_graph, Lin.Map.comp_apply]
  exact ⟨by rintro ⟨_, ⟨y, -, rfl⟩, rfl⟩; exact ⟨g _ y, trivial, by rw [back _ p, (one ⟨int.mem, (mB _ mem).2.2⟩ _).2]⟩, fun ⟨y, _, e⟩ => ⟨_, ⟨_, trivial, rfl⟩, e⟩⟩

end SteinbergForms.Canonical.Model
