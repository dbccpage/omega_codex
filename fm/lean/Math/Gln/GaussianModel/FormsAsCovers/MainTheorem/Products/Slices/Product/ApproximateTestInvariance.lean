import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.Slices.Product.NearlyIsomorphicPairs

noncomputable section

namespace FormsAsCovers.Summit.Products.Lat

open Grand.Limit Filter Topology Finset Stage Steps

variable {P ι : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {H : (convex P).Convex} {F : Frame ι X H} {W : Stage F} {𝒟 : Family W} {E : Stage F}
  {g o : Point} {I : W.Part} {I' : E.Part} {q : ℕ} {A η : ℝ} {τ : ι → Transport.Test H} {c : Copy W E} {π : E.Endo 0} {𝒟' : Family E}

namespace Product

section
open CategoryTheory GaussianFoundations.Laurent QuaternionForms Grand RamanujanBound Products.Union

variable {Y Y' : X.Over} {M : Y.Mod H} {M' : Y'.Mod H} {α : Type} [Fintype α] {a : α → Deg H}

theorem rank_block (x) (p : ∀ i, M.obj (a i) →ₗ[Y.Cᵐᵒᵖ] M.obj (a i)) : Transport.mapRank (V := (M.obj <| a ·)) (W := (M.obj <| a ·))
    (fun j i => ModuleCat.ofHom ((M.act (a i) (a j) (x j i)).hom ∘ₗ p i)) = xs (.map (Model.block M a a x) (.pi .univ (p · |>.range))) ⊥ := by
  rw [Transport.mapRank, xs]; congr 2
  refine le_antisymm (fun _ ⟨v, e⟩ => ⟨fun i => p i (v i), fun i _ => ⟨_, rfl⟩, by rw [← e]; ext; simp⟩) ?_
  rintro _ ⟨v, m, rfl⟩
  choose u e using fun i => m i trivial
  exact ⟨u, by ext; simp [e]⟩

theorem rank_matrix_eq_of_copy [∀ a, IsLat Y.C (M.obj a)] {w} {f : Rough.Copy w M M'} {x x'} {V : ∀ i, Submodule _ (M.obj (a i))} {V' : ∀ i, Submodule _ (M'.obj (a i))}
    (h : ∀ i, f.Holds (a i) (V i) (V' i)) : letI l := Model.block M a a x; letI l' := Model.block M' a a x'
    (∀ j i, f.Takes (a i) (a j) (M.act _ _ (x j i)).hom (M'.act _ _ (x' j i)).hom) →
    xs (.map l' (.pi .univ fun i => (V' i).map (f.lim (a i) (a i) .id))) ⊥ = w * xs (.map l (.pi .univ V)) ⊥ := fun t => by
  choose p e e' using fun i => (h i).exists_proj
  have := f.rank (a := a) (b := a) (fun j i => ModuleCat.ofHom ((M.act (a i) (a j) (x j i)).hom ∘ₗ p i)) (h · |>.1) (h · |>.1)
  simp only [ModuleCat.hom_ofHom, fun j i => (t j i).after (h i).1 (p i)] at this
  rw [rank_block, rank_block] at this
  simpa only [e, e'] using this

theorem takes_coef (c : Copy W E) (x : F.Axis) (θ n U T) {a b : Deg H} (p : IsConvex a.1) (q : IsConvex b.1) (e : U.card = T.card + 1 → b - a = F.deg (x.i.by θ) n) :
    letI u (W : Stage F) := ((W.M n).act a b (Koszul.coef (fun j => (W.Y n).all.cen (F.deg (x.i.by θ) n) ((W.vertex x θ j).1 n)) U T).1).hom
    (c.level n).Takes a b (u W) (u E) := by
  let φ (W : Stage F) : Subring.center ((W.Y n).all.Alg H) →+ _ := .mk' (fun z => ((W.M n).act a b z.1).hom) (by simp)
  let z (W : Stage F) j := (W.Y n).all.cen (F.deg (x.i.by θ) n) ((W.vertex x θ j).1 n)
  let K := AddSubgroup.ofSub {u : _ × _ | (c.level n).Takes a b u.1 u.2} ⟨0, c.takes_zero p q⟩ fun _ s _ t => by rw [← sub_eq_add_neg]; exact Rough.Copy.Takes.sub s t
  change (φ W (Koszul.coef (z W) U T), φ E (Koszul.coef (z E) U T)) ∈ K
  rw [Koszul.coef, Koszul.coef, map_sum, map_sum, prod_mk_sum]
  refine K.sum_mem fun i m => ?_
  split_ifs with k
  · rw [map_zsmul, map_zsmul]
    refine K.zsmul_mem (x := (φ W (z W i), φ E (z E i))) ?_ _
    replace e := e (k ▸ (card_erase_add_one m).symm)
    have := c.takes_form (x.Q.power_mem θ n i) p q e
    simp only [Model.Over.mul, e] at this; exact this
  · rw [map_zero, map_zero]; exact K.zero_mem

theorem fault_copy (corner : c.IsCorner π) (x : F.Axis) (θ) {Z : W.Sub} {Z' : E.Sub} (near : ∀ T : Finset (Fin (x.r + 1)), letI r := g + #T • x.i.by θ
    ∃ S S', c.Holds r S S' ∧ gap r ↓Z ↓S + gap r ↓Z' ↓(π.push S') ≤ η) : fault (E.vertex x θ) g Z' ⊤ ≤ fault (W.vertex x θ) g Z ⊤ + 2 ^ (x.r + 2) * η := by
  choose S S' holds near using near
  let r (T : Finset (Fin (x.r + 1))) := g + #T • x.i.by θ
  have lim := (tendsto_finsetSum univ fun T _ => ((tendsto_excess₂ (r T) Z (S T)).add (tendsto_excess₂ (r T) (S T) Z)).add
    ((tendsto_excess₂ (r T) Z' (π.push (S' T))).add (tendsto_excess₂ (r T) (π.push (S' T)) Z'))).const_mul 2
  refine (le_of_tendsto_of_tendsto (tendsto_fault ..) ((tendsto_fault g Z x θ).add lim) ?_).trans
    (add_le_add le_rfl ((mul_le_mul_of_nonneg_left (sum_le_card_nsmul _ _ η fun T _ => near T) zero_le_two).trans_eq (by simp; ring)))
  filter_upwards [eventually_all.2 fun T => (holds T).first] with n h
  have p T := F.convex_deg (r T) n
  have rank := rank_matrix_eq_of_copy (a := fun T => F.deg (r T) n) h fun U T => takes_coef c x θ n U T (p T) (p U) fun e => by simp only [r, e, succ_nsmul, F.deg_add]; abel
  have size : xs (.pi .univ fun T => (π.push (S' T) n).1 (F.deg (r T) n)) ⊥ = E.unit n / W.unit n * xs (.pi .univ fun T => (S T n).1 (F.deg (r T) n)) ⊥ := by
    rw [← Submodule.pi_univ_bot, relLength_pi₂, ← Submodule.pi_univ_bot, relLength_pi₂, mul_sum]
    exact sum_congr rfl fun T _ => corner.push (p T) _ ▸ (h T).excess_map_lim_bot_eq_mul
  erw [← funext fun T => corner.push (p T) (S' T)] at rank
  have key {W : Stage F} (S S') (D := W.koszul x θ n fun T => F.deg (r T) n) : (xs S' ⊥ - 2 * xs (.map D S') ⊥) / W.unit n ≤
      (xs S ⊥ - 2 * xs (.map D S) ⊥ + 2 * (xs S' S + xs S S')) / W.unit n := div_le_div_of_nonneg_right (by
    linarith [relLength_triangle₂ S' S ⊥, relLength_triangle₂ (.map D S) (.map D S') ⊥, relLength_map_le₂ D S S', relLength_nonneg S' S]) (W.pos n).le
  have a := key (W := W) (.pi .univ fun T => (Z n).1 _) (.pi .univ fun T => (S T n).1 _) (W.koszul x θ n _)
  have b := key (W := E) (.pi .univ fun T => (π.push (S' T) n).1 _) (.pi .univ fun T => (Z' n).1 _) (E.koszul x θ n _)
  simp only [exactnessDefectAt_eq, Pi.bot_apply, GradedSubmodules.bot_apply, Submodule.pi_univ_bot, term_eq, sum_add_distrib, ← sum_div, ← relLength_pi₂]
  have scale {u v : ℝ} (e : u = E.unit n / W.unit n * v) : u / E.unit n = v / W.unit n := by rw [e]; field_simp [(E.pos n).ne']
  linear_combination a + b + scale size - 2 * scale rank

theorem eventually_holds (corner : c.IsCorner π) (h : W.plain.Def g I) (k : E.plain.Def g I') (t : c.Tracks g I I') (z : o .round = 0 ∧ o .rest = 0) (p : 0 < η) :
    ∀ᶠ j in atTop, ∃ S S', c.Holds (g + o) S S' ∧ jump (g + o) S + jump (g + o) (π.push S') + gap (g + o) ↓(approx g I j) ↓S +
      gap (g + o) ↓(approx g (π.map I') j) ↓(π.push S') ≤ 6 * η := by
  filter_upwards [((approx_spec h).tends o).eventually_le_const p, ((approx_spec (add_zero g ▸ k.plain_map π)).tends o).eventually_le_const p] with j a b
  have tame {E : Stage F} {I} (h : E.plain.Def g I) : Part.IsTame (⨆ φ, (E.monomial (e := o) φ).endo.map I) (g + o) :=
    frequently_iSup (·.sup · (h.has.pos.add o)) fun _ => h.tame.map h.has _
  obtain ⟨⟨N, N'⟩, ⟨x, y⟩, holds⟩ := ((((tame h).eventually_jump p).prod_mk ((tendsto_image ..).eventually
    (((tame k).map (h.has.pos.add o) π).eventually_jump p))).and_frequently (t.span o)).exists
  have map {I J} (s : Sits (g + o) I J) : Sits (g + o + 0) (π.map I) (π.map J) := (Endo.endo_excess_map_eq_comap corner.shift ..).trans_le (s.mono le_rfl (π.gc.le_u_l J))
  have v := gap_eq_zero.2 ((gap_eq_zero.1 (k.gap_monomial z.1 z.2)).imp map map)
  rw [add_zero] at y v; rw [π.map_span] at v
  refine ⟨N, N', holds, ?_⟩
  linarith [x.1, y.1, (gap_le_add ..).trans (add_le_add a ((gap_le_add ..).trans (add_le_add (h.gap_monomial z.1 z.2).le x.2))),
    (gap_le_add ..).trans (add_le_add b ((gap_le_add ..).trans (add_le_add v.le y.2)))]

end

variable [NeZero d] (m : c.Maps π 𝒟 𝒟') (h : 𝒟.Def g I) (k : 𝒟'.Def g I') (t : c.Tracks g I I')

omit [NeZero d] in
include m k in
theorem def_corner : E.plain.Def g (π.map I') := add_zero g ▸ (m.fine'.plain k).plain_map π

include m h k t

theorem spanIrregularity_map_le : (π.map I').spanIrregularity q g ≤ I.spanIrregularity q g := by
  have a := trend h m.fine; have b := trend (def_corner m k) (Family.isFine_plain E)
  refine sub_nonpos.1 (Under.le ?_ ((b.flaws _).sub (a.flaws _)))
  simp only [fun j => defect_eq_sum_fault_of_isTame (a.tame j), fun j => defect_eq_sum_fault_of_isTame (b.tame j), ← sum_sub_distrib]
  refine (Under.sum fun o i => Under.sum (c := fun _ => 0) fun j _ ε p => ?_).mono (fun _ => le_rfl) (by simp)
  obtain ⟨η, p, small⟩ := exists_pos_mul_lt p (2 ^ ((F.axis j).r + 2) * 6)
  have z (n : ℕ) : letI o := o + n • (F.axis j).i.by (grid q 1 1 1 (F.axis j).i); o .round = 0 ∧ o .rest = 0 := by
    obtain ⟨_, -, _, -, _, -, rfl⟩ := mem_box i
    fin_cases j <;> simp [grid, Frame.axis]
  filter_upwards [eventually_all.2 fun T : Finset (Fin ((F.axis j).r + 1)) => eventually_holds m.corner (m.fine.plain h) (m.fine'.plain k) t (z #T) p] with n near
  refine sub_le_iff_le_add'.2 ((fault_copy (η := 6 * η) m.corner _ _ fun T => ?_).trans (add_le_add le_rfl (by linarith)))
  obtain ⟨S, S', holds, l⟩ := near T
  rw [add_assoc]
  exact ⟨S, S', holds, (le_add_of_nonneg_left (add_nonneg (jump_nonneg ..) (jump_nonneg ..))).trans ((add_assoc ..).ge.trans l)⟩

theorem test_corner (prep : c.IsPrepared) (bounds : F.Bounds (grid q 1 1 1) τ A) : |(π.map I').test τ q g - I.test τ q g| ≤ F.cost (grid q 1 1 1) * A * I.spanIrregularity q g := by
  have a := trend h m.fine; have b := trend (def_corner m k) (Family.isFine_plain E)
  refine le_trans ?_ (bounds.cost_ruleNearThreshold_mul_le (c := 1) (by norm_cast; exact Nat.succ_le_of_lt (by positivity)) (Part.spanIrregularity_nonneg (m.fine.plain h) q))
  refine Family.le_of_forall_mul (F.ruleNearThresholdCost (grid q 1 1 1) * A * 6) fun η p => (le_of_tendsto_of_tendsto ((b.tendsto_test_limUnder bounds).sub (a.tendsto_test_limUnder bounds)).abs
    (((a.flaws (grid q 1 1 1)).add_const (6 * η)).const_mul (F.ruleNearThresholdCost (grid q 1 1 1) * A)) ?_).trans_eq (by rw [Part.spanIrregularity]; ring)
  filter_upwards [Nat.hyperfilter_le_atTop <| (F.wideBox (grid q 1 1 1)).eventually_all.2 fun o i => eventually_holds (o := o) m.corner (m.fine.plain h) (m.fine'.plain k) t
    (by obtain ⟨_, -, _, -, _, -, rfl⟩ := mem_box i; simp [grid]) p] with j near
  exact bounds.copy m.corner (fun o i => ⟨b.tame j o, near o i⟩) prep (by positivity)

theorem pairs_corner (wide : 2 * F.centre (grid q 1 1 1) + F.span (grid q 1 1 1) < q) (one : 1 ≤ g .slow) : Pairs E.plain q (Scalar.one E).endo g (π.map 𝒟'.bot) (π.map I') 𝒟'.bot (m.map g I) 0 := by
  refine .of_compl (Family.isFine_plain E) wide one ⟨def_corner m (.bot k.has), def_corner m k, m.fine'.plain (.bot k.has), m.fine'.plain (m.def_copy h)⟩ fun i _ j _ => ?_
  generalize grid q i j 0 = o
  have plain I : E.plain.span o I = span o I := by rw [Family.span, Family.bot, Order.Ideal.principal_bot, sup_bot_eq]
  simp only [plain]
  refine ⟨le_of_eq ?_, by rw [← span_sup]; exact (gap_eq_zero.2 ((gap_eq_zero.1 (m.gap_map h t)).imp (·.span o) (·.span o))).le⟩
  refine gap_eq_zero.2 ⟨.of_le (le_inf (span_mono o (π.gc.monotone_l (k.bot_le m.fine'))) (span_mono o (m.fine'.map_bot m.op_corner))), ?_⟩
  have a := excess_inf_right₂ (g + o) (span o (π.map I')) (span o 𝒟'.bot) (span o (π.map 𝒟'.bot))
  have b := (Endo.endo_excess_map_eq_comap m.corner.shift (g + o) (π.map (span o I')) _).trans_le (excess_mono₂ le_rfl (π.gc.le_u_l (span o 𝒟'.bot)) _)
  rw [inf_of_le_right (span_mono o (m.fine'.map_bot m.op_corner))] at a; rw [add_zero] at b
  replace b := ((m.corner.sits_map ..).excess_le_excess₂ (.of_le le_rfl)).trans b
  rw [π.map_span, π.map_span] at b
  exact show _ ≤ _ by linarith

end Product

namespace Family.Suits

open Product

variable [NeZero d] {U : Setup F} (s : 𝒟.Suits U q) (one : 1 ≤ g .slow)
include s one

theorem defect_map_copy_le (s' : Suits 𝒟' U q) (m : c.Maps π 𝒟 𝒟') (h : 𝒟.Def g I) : (m.map g I).spanIrregularity q g ≤ I.spanIrregularity q g := by
  obtain ⟨I', k, t⟩ := m.exists_tracks h
  have := (pairs_corner m h k t s.wide one).irregularity_extension_le rfl
  rw [add_zero] at this
  linarith [spanIrregularity_map_le (q := q) m h k t, spanIrregularity_map_le (q := q) m (.bot h.has) (.bot k.has) (.principal (m.base h.has)), s.spanIrregularity_bot one h.has, s'.spanIrregularity_bot one k.has]

theorem test_copy (bounds : F.Bounds (grid q 1 1 1) τ A) (s' : Suits 𝒟' U q) (m : c.Maps π 𝒟 𝒟') (prep : c.IsPrepared) (h : 𝒟.Def g I) :
    |(m.map g I).test τ q g - 𝒟'.bot.test τ q g - (I.test τ q g - 𝒟.bot.test τ q g)| ≤ F.cost (grid q 1 1 1) * A * (3 * I.spanIrregularity q g) := by
  obtain ⟨I', k, t⟩ := m.exists_tracks h
  have base : c.Tracks g 𝒟.bot 𝒟'.bot := .principal (m.base h.has)
  have a := (pairs_corner m h k t s.wide one).test_le bounds (y := 2 * I.spanIrregularity q g) (by
    rw [add_zero]
    linarith [spanIrregularity_map_le (q := q) m h k t, spanIrregularity_map_le (q := q) m (.bot h.has) (.bot k.has) base, s.spanIrregularity_bot one h.has, s'.spanIrregularity_bot one k.has, s.defect_map_copy_le one s' m h])
  have b := test_corner m h k t prep bounds
  have e := test_corner m (.bot h.has) (.bot k.has) base prep bounds
  rw [add_zero] at a; rw [s.spanIrregularity_bot one h.has] at e; rw [abs_le] at a b e ⊢
  constructor <;> linarith [a.1, a.2, b.1, b.2, e.1, e.2]

end Family.Suits

end FormsAsCovers.Summit.Products.Lat
