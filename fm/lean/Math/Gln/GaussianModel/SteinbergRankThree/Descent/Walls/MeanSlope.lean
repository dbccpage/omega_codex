import Gln.GaussianModel.SteinbergRankThree.Descent.Walls.FiltrationProducts
import Gln.GaussianModel.MaassForms.Variety.Axiomatic.Sheaves.ClassRelations

namespace SteinbergRankThree.Descent.Walls
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms RankTwoForms.Surf Real

namespace Transport

section
variable {Ω : Lin} [Tensor Ω] {f g : Ω.Map Unit Unit} {N M Q : Ω.Sub Unit} {R : Set Site}

theorem image_inf (i : Indep f.graph M) (n : Indep N M) : f.image (N ⊓ M) = f.image N ⊓ M :=
  (le_inf (f.image_mono inf_le_left) ((f.image_mono inf_le_right).trans (Varieties.Printed.Sheaves.image_le_self i))).antisymm
    (Varieties.Printed.Sheaves.image_inf i n)

theorem image_mul (a : On R f.graph) (b : On Rᶜ g.graph) (n : On R N) (m : On Rᶜ M) : (f.comp g).image (N ⊓ M) = f.image N ⊓ g.image M := by
  rw [Lin.Map.image_comp, inf_comm N, image_inf (f := g) (by sites) (by sites), inf_comm, image_inf (by sites) (by sites)]

theorem exists_perm (σ) (f : Ω.Map Unit Unit) : ∃ g : Ω.Map Unit Unit, g.graph = perm σ f.graph ∧ ∀ N, g.image (perm σ N) = perm σ (f.image N) :=
  ⟨.ofGraph (perm σ f.graph) (by rw [← Hom.map_map]; simp) (by rw [← Hom.map_comap]; simp), by simp, by simp [Lin.Map.image]⟩

theorem rk_image (d : Disjoint Q f.ker) (l : N ≤ Q) : rk (f.image N) = rk N := by rw [Lin.Map.rk_image, excess_eq_rank_sub_rank_inf₂, (d.mono_left l).eq_bot]; simp

theorem excess_sup_finset_inf_le_sum {α : Type} {J : α → Ω.Sub Unit} (i : ∀ a, Indep M (J a)) (s : Finset α) : exc N (M ⊔ s.inf J) ≤ ∑ a ∈ s, exc N (M ⊔ J a) := by
  induction s using Finset.cons_induction with
  | empty => simp [exc]
  | cons a s _ h =>
    have e := inf_sup_pow (i a).symm (show Indep (s.inf J) M by sites)
    simp only [Maass.Cut.pow_unit, sup_comm _ M] at e
    grw [Finset.inf_cons, Finset.sum_cons, e, GaussianFoundations.excess_inf_le₂, h]

end

variable {K F : RankTwoForms.Ground} {e : K.Hom F} {A B : (Fun K.k).Sub Unit} {l : Multiset (Piece K)} {R T : Set Site} {J J' Q N Y Y' : (Fun F.k).Sub Unit}
  {g : (Fun F.k).Map Unit Unit} {t m m' m₂ m₂' : ℝ}

theorem chern_image (q : F.S.V.const Q) (c : F.S.V.const g.graph) (d : Disjoint Q g.ker) (le : Y ≤ Q) : F.S.chern (g.image Y) = F.S.chern Y := by
  simp only [← poles_eq_chern]
  have rel x y : (g.graph ⊓ Q.comap .fst).Rel x y ↔ g x = y ∧ x ∈ Q := and_congr Lin.Map.rel_graph (by simp)
  refine (poles_congr (R := g.graph ⊓ Q.comap .fst) (by in_class) ?_ ?_).symm <;> ext x
  · simp only [Lin.Sub.mem_relImage, rel, Lin.Map.mem_image]; exact exists_congr fun _ => and_congr_right fun m => and_iff_left (le m)
  · have e : g.preimage (g.image Y) ⊓ Q = Y := by rw [Lin.Map.preimage_image, sup_inf_assoc_of_le _ le, d.symm.eq_bot, sup_bot_eq]
    conv_rhs => rw [← e]
    simp only [Lin.Sub.mem_relPreimage, rel]
    exact ⟨by rintro ⟨_, m, rfl, q⟩; exact ⟨Lin.Map.mem_preimage.2 m, q⟩, fun ⟨m, q⟩ => ⟨_, Lin.Map.mem_preimage.1 m, rfl, q⟩⟩

theorem lie_mono (h : Lie R l) (s : R ⊆ T) : Lie T l := fun p m => ⟨On.mono (h p m).1 s, On.mono (h p m).2 s⟩

theorem exists_lie (l : Multiset (Piece K)) : ∃ R : Set Site, R.Countable ∧ Lie R l := by
  have : Finite {p // p ∈ l} := l.finite_toSet
  obtain ⟨R, c, a⟩ := exists_on_family fun p : {p // p ∈ l} => p.1.lower
  obtain ⟨T, d, b⟩ := exists_on_family fun p : {p // p ∈ l} => p.1.upper
  exact ⟨_, c.union d, fun p m => ⟨On.inl (a ⟨p, m⟩), On.inr (b ⟨p, m⟩)⟩⟩

theorem filters_perm (h : Filters A B l) (σ : Equiv.Perm Site) : ∃ m, Filters (perm σ A) (perm σ B) m ∧ (∀ R, Lie R l → Lie (σ '' R) m) ∧
    ∀ Y f, total e (perm σ Y) m f = total e Y l f := by
  induction h with
  | single p =>
    refine ⟨_, .single ⟨perm σ p.lower, perm σ p.upper, p.slope, by simpa using p.lower_mem, by simpa using p.upper_mem, (perm σ).mono p.le, fun Y y a b => ?_⟩,
      by simp, fun Y f => ?_⟩
    · simpa [← poles_eq_chern] using p.bound (Y := perm σ⁻¹ Y) (by simpa) (by simpa using (perm σ⁻¹).mono a) (by simpa using (perm σ⁻¹).mono b)
    · have r (A : (Fun K.k).Sub Unit) : rk (perm σ Y ⊓ Fun.map e.emb (perm σ A)) = rk (Y ⊓ Fun.map e.emb A) :=
        Eq.trans (by simp) ((perm σ).rk_eq (Y ⊓ Fun.map e.emb A))
      simp only [total_single, Piece.part, r]
  | add _ _ a b =>
    obtain ⟨_, f, o, a⟩ := a; obtain ⟨_, g, o', b⟩ := b
    exact ⟨_, f.add g, fun R r => lie_add.2 ((lie_add.1 r).imp (o R) (o' R)), by simp [a, b]⟩

variable (e t J m m₂) in
structure Edge where
  Q : (Fun F.k).Sub Unit
  g : (Fun F.k).Map Unit Unit
  l : Multiset (Piece K)
  const : F.S.V.const Q
  pos : 0 < rk Q
  apart : Indep J Q
  graph : F.S.V.const g.graph
  inj : Disjoint Q g.ker
  filters : Filters ⊥ ⊤ l
  first : total e (g.image (J ⊓ Q)) l (fun x => exp (t * x)) ≤ m * rk Q
  second : total e (g.image Q) l (fun x => exp (2 * t * x)) ≤ m₂ * rk Q

theorem disjoint_of_rk (h : rk (g.image Q) = rk Q) : Disjoint Q g.ker := by
  rw [Lin.Map.rk_image, excess_eq_rank_sub_rank_inf₂, sub_eq_self] at h; exact disjoint_iff.2 (by simpa using h)

theorem Edge.perm (d : Edge e J t m m₂) {σ : Equiv.Perm Site} (h : perm σ J = J') : ∃ c : Edge e J' t m m₂,
    c.Q = GaussianFoundations.perm σ d.Q ∧ c.g.graph = GaussianFoundations.perm σ d.g.graph ∧ ∀ R, Lie R d.l → Lie (σ '' R) c.l := by
  subst h
  obtain ⟨g, a, b⟩ := exists_perm σ d.g
  obtain ⟨l, f, o, s⟩ := filters_perm (e := e) d.filters σ
  exact ⟨⟨_, g, l, by simpa using d.const, by simpa only [Emb.rk_eq] using d.pos, d.apart.perm σ, a ▸ F.S.V.const.perm_mem _ d.graph,
    disjoint_of_rk (by rw [b, Emb.rk_eq, Emb.rk_eq, rk_image d.inj le_rfl]), by simpa using f, by rw [← Hom.map_inf, b, s, Emb.rk_eq]; exact d.first,
    by rw [b, s, Emb.rk_eq]; exact d.second⟩, rfl, a, o⟩

theorem Edge.off (d : Edge e J t m m₂) (r : R.Countable) (s : T.Countable) (o : On Rᶜ J) :
    ∃ c : Edge e J t m m₂, On (R ∪ T)ᶜ c.Q ∧ On Rᶜ c.g.graph ∧ Lie Rᶜ c.l := by
  obtain ⟨S, U, cs, cu, dis, j, q⟩ := d.apart.exists_countable
  obtain ⟨V, cv, g⟩ := exists_on d.g.graph
  obtain ⟨W, cw, l⟩ := exists_lie d.l
  obtain ⟨σ, fix, new⟩ := exists_copy (cs.mono (Set.sdiff_subset (t := R))) (((cu.union cv).union cw).mono Set.sdiff_subset) (r.union s) Set.disjoint_sdiff_right
  obtain ⟨c, a, b, o'⟩ := d.perm (On.fixed (On.inter j o) fix)
  replace new x m := Set.disjoint_right.1 new (Set.mem_image_of_mem σ (x := x) m)
  have all {X} (h : X ⊆ U ∪ V ∪ W) : σ '' X ⊆ Rᶜ := Set.image_subset_iff.2 fun x m r => new x ⟨h m, fun s => s.2 (fix x s ▸ r)⟩ (.inl r)
  exact ⟨c, a ▸ On.mono (On.image q σ) (Set.image_subset_iff.2 fun x m => new x ⟨.inl (.inl m), fun s => Set.disjoint_left.1 dis s.1 m⟩),
    b ▸ On.mono (On.image g σ) (all (by grind)), lie_mono (o' W l) (all Set.subset_union_right)⟩

theorem total_exp {m : Multiset (Piece K)} (t : ℝ) : (total e Y l fun x => total e Y' m fun y => exp (t * (x + y))) =
    (total e Y l fun x => exp (t * x)) * total e Y' m fun x => exp (t * x) := by
  simp only [mul_add, exp_add, total_mul]
  rw [mul_comm, ← total_mul]; simp only [mul_comm]

theorem Edge.mul (d : Edge e J t m m₂) (d' : Edge e J' t m' m₂') (i : Indep J J') : Nonempty (Edge e (J ⊓ J') t (m * m') (m₂ * m₂')) := by
  obtain ⟨S, T, cs, ct, dis, j, j'⟩ := i.exists_countable
  obtain ⟨a, q, g, l⟩ := d.off ct ct (by sites)
  obtain ⟨U, cu, u⟩ := exists_on a.Q
  obtain ⟨V, cv, v⟩ := exists_on a.g.graph
  obtain ⟨W, cw, w⟩ := exists_lie a.l
  obtain ⟨R, r, j, j', q, g, l⟩ : ∃ R : Set Site, R.Countable ∧ On R J ∧ On Rᶜ J' ∧ On R a.Q ∧ On R a.g.graph ∧ Lie R a.l :=
    ⟨(S ∪ U ∪ V ∪ W) \ T, (((cs.union cu).union cv).union cw).mono Set.sdiff_subset, by sites, by sites, by sites, by sites,
      fun p m => ⟨On.inter (On.inr (w p m).1) (l p m).1, On.inter (On.inr (w p m).2) (l p m).2⟩⟩
  obtain ⟨b, q', g', l'⟩ := d'.off r r j'
  obtain ⟨n, f, -, -, s⟩ := a.filters.mul b.filters l l'
  have rq : rk (a.Q ⊓ b.Q) = _ := Indep.rk_inf (by sites)
  have prod {Y Y' t m m'} (y : On R Y) (y' : On Rᶜ Y') (h : total e (a.g.image Y) a.l (fun x => exp (t * x)) ≤ m * rk a.Q)
      (h' : total e (b.g.image Y') b.l (fun x => exp (t * x)) ≤ m' * rk b.Q) :
      total e ((a.g.comp b.g).image (Y ⊓ Y')) n (fun x => exp (t * x)) ≤ m * m' * rk (a.Q ⊓ b.Q) := by
    rw [image_mul g g' y y', s e _ (by sites) (by sites), total_exp, rq, mul_mul_mul_comm]
    exact mul_le_mul h h' (total_nonneg fun _ => exp_nonneg _) ((total_nonneg fun _ => exp_nonneg _).trans h)
  refine ⟨a.Q ⊓ b.Q, a.g.comp b.g, n, Class.inf _ a.const b.const, rq ▸ mul_pos a.pos b.pos, by sites [a.apart, b.apart], ?_, disjoint_of_rk ?_, by simpa using f,
    inf_inf_inf_comm J a.Q .. ▸ prod (by sites) (by sites) a.first b.first, prod q (by sites) a.second b.second⟩
  · rw [Lin.Map.graph_comp]; exact Class.relComp _ a.graph b.graph
  · rw [image_mul g g' q (by sites), Indep.rk_inf (by sites), rq, rk_image a.inj le_rfl, rk_image b.inj le_rfl]

theorem edge_top : Nonempty (Edge e ⊤ t 1 1) :=
  ⟨⊤, .ofMat 1, _, Class.top _, by simp, by simp, by rw [Lin.Map.graph_ofMat]; exact Class.relOfMat .., disjoint_of_rk (by simp),
    .single ⟨⊥, ⊤, 0, Class.bot _, Class.top _, le_top, fun Y _ _ _ => by linarith [Slopes.height_nonneg (S := K.S) Y, show dot (1, 0) (K.S.chern ⊥) = 0 by simp]⟩,
    by simp [Piece.part], by simp [Piece.part]⟩

theorem edge_knife {V} {α : Type} {J : α → _} (b : Blade e V t m m₂) (k : Knife F.S.V.const V J) (s : Finset α) :
    Nonempty (Edge e (s.inf J) t (m ^ s.card) (m₂ ^ s.card)) := by
  obtain ⟨I, Q, g, l, v, q, p, i, c, d, f, one, two⟩ := b
  induction s using Finset.cons_induction with
  | empty => simpa using edge_top
  | cons a s n h =>
    obtain ⟨σ, -, eq⟩ := sys_eq_iff.1 (v.trans (k.copy a).symm)
    obtain ⟨c, -⟩ := Edge.perm ⟨Q, g, l, q, (rk_nonneg Q).lt_of_ne' (by simpa using p), i, c, d, f, one, two⟩ eq
    rw [Finset.inf_cons, Finset.card_cons, pow_succ', pow_succ']
    exact c.mul h.some (Indep.of_apart (Class.finsetInf _ fun b m => (k.indep b a (by grind)).apart)).symm

theorem total_sub_le (h : Y ≤ Y') (f : ℝ → ℝ) :
    total e Y' l f - total e Y l f ≤ √((total e Y' l (fun _ => 1) - total e Y l fun _ => 1) * total e Y' l (f · ^ 2)) := by
  have d := discrim_le_zero (a := total e Y' l (f · ^ 2)) (b := 2 * (total e Y' l f - total e Y l f)) (c := total e Y' l (fun _ => 1) - total e Y l fun _ => 1) fun x => by
    have := total_mono (e := e) (l := l) h (f := fun y => x ^ 2 * f y ^ 2 + 2 * x * f y + 1) fun y => by linarith [sq_nonneg (x * f y + 1)]
    simp only [total_add, total_mul] at this
    linarith [mul_nonneg (sq_nonneg x) (total_nonneg (e := e) (Y := Y) (l := l) fun y => sq_nonneg (f y))]
  exact le_sqrt_of_sq_le (by unfold discrim at d; linarith)

theorem total_id_le {w μ} (p : 0 < t) (w0 : 0 < w) (one : total e Y l (fun _ => 1) = w) (h : (total e Y l fun x => exp (t * x)) ≤ exp (t * μ) * m * w) :
    total e Y l id ≤ (μ + log m / t) * w := by
  obtain ⟨a, mean⟩ : ∃ a, total e Y l id = a * w := ⟨_, (div_mul_cancel₀ _ w0.ne').symm⟩
  have j := total_le (e := e) (Y := Y) (l := l) (f := fun x => exp (t * a) * t * id x + exp (t * a) * (1 - t * a) * 1) (g := fun x => exp (t * x)) fun q _ => by
    have := mul_le_mul_of_nonneg_left (add_one_le_exp (t * q.slope - t * a)) (exp_nonneg (t * a))
    rw [← exp_add, add_sub_cancel] at this; dsimp only [id]; linarith
  rw [total_add, total_mul, total_mul, one, mean] at j
  have le : exp (t * a - t * μ) ≤ m := by rw [exp_sub, div_le_iff₀' (exp_pos _)]; exact le_of_mul_le_mul_right (by linarith) w0
  grw [mean, ← (le_log_iff_exp_le ((exp_pos _).trans_le le)).2 le]
  exact le_of_eq (by field_simp; ring)

theorem Edge.meanWall (d : Edge e J t m m₂) {C μ η} (p : 0 < t) (a : K.S.V.Subsheaf A) (b : K.S.SlopeBound (1, 0) A ⊤ μ) (c : F.S.V.const C) (le : C ≤ N)
    (i : Indep N J) (i' : Indep (Fun.map e.emb A) J) (pos : 0 < exc C (Fun.map e.emb A)) (small : exc C (Fun.map e.emb A ⊔ J) ≤ η * exc N (Fun.map e.emb A)) :
    ∃ Y, F.S.cls Y = F.S.cls (sys C (Fun.map e.emb A)) ∧
      MeanWall e (μ + log ((m + √(η * m₂)) * exc N (Fun.map e.emb A) / exc C (Fun.map e.emb A)) / t) Y := by
  generalize eb : Fun.map e.emb A = B at *
  obtain ⟨R, r, n, ob, j⟩ : ∃ R : Set Site, R.Countable ∧ On R N ∧ On R B ∧ On Rᶜ J := by
    obtain ⟨R, _, r, -, _, _, _⟩ := i.exists_countable; obtain ⟨S, _, s, -, _, _, _⟩ := i'.exists_countable
    exact ⟨_, r.union s, by sites, by sites, by sites⟩
  obtain ⟨T, ct, oc⟩ := exists_on C
  obtain ⟨⟨Q, g, l, q, q0, jq, cg, inj, f, one, two⟩, oq, og, ol⟩ := d.off r ct j
  dsimp only at oq og ol
  obtain ⟨L, f, -, -, mul⟩ := (Filters.single ⟨A, ⊤, μ, a, Class.top _, le_top, b⟩).mul f (lie_single.2 ⟨(Fun.map e.emb).on_iff.1 (eb ▸ ob), Class.top _⟩) ol
  simp only [sup_bot_eq] at f
  have prod {Y} (t) (y : On Rᶜ Y) : total e (N ⊓ Y) L (fun x => exp (t * x)) = exc N B * exp (t * μ) * total e Y l fun x => exp (t * x) := by
    rw [mul e _ n y, total_exp]; simp [Piece.part, eb, excess_eq_rank_sub_rank_inf₂]
  have rank {Y} (y : Indep Y Q) : rk (g.image (Y ⊓ Q)) = rk Y * rk Q := (rk_image inj inf_le_right).trans y.rk_inf
  have old {Y} (y : On R Y) : g.image (Y ⊓ Q) = Y ⊓ g.image Q := by rw [inf_comm, image_inf (by sites) (by sites), inf_comm]
  have meet : g.image (C ⊓ Q) ⊓ B = g.image (C ⊓ B ⊓ Q) := calc
    _ = g.image (C ⊓ Q) ⊓ g.image (B ⊓ Q) := by have := g.image_mono (inf_le_right : C ⊓ Q ≤ Q); rw [old ob]; order
    _ = _ := by rw [← Lin.Map.image_inf_preimage, Lin.Map.preimage_image, inf_assoc, inf_comm Q, sup_inf_assoc_of_le _ inf_le_right, inj.symm.eq_bot, sup_bot_eq, inf_assoc]
  have share : exc (g.image (C ⊓ Q)) B = exc C B * rk Q := by rw [excess_eq_rank_sub_rank_inf₂, meet, rank (by sites), rank (by sites), excess_eq_rank_sub_rank_inf₂, sub_mul]
  have const : F.S.V.const (g.image (C ⊓ Q)) := Class.relImage _ cg (Class.inf _ c q)
  have sb := eb ▸ subsheaf_change e a
  refine ⟨_, ?_, _, A, L, const, f, ?_, by rw [eb, share]; positivity, rfl⟩ <;> rw [eb]
  · apply smul_right_injective _ (mul_pos pos q0).ne'
    conv_lhs => rw [← share]
    dsimp only
    rw [← Chern.kernel const sb.1, meet, chern_image q cg inj inf_le_right, Chern.inf_const (Class.inf _ (subsheaf_const c) sb) q (by sites), Chern.kernel c sb.1,
      smul_smul, mul_comm]
  have all Y : total e Y L (fun _ => 1) = exc Y B := by simp [f.total_one, eb, excess_eq_rank_sub_rank_inf₂]
  refine total_id_le p (by rw [share]; positivity) (all _) ?_
  have source : g.image (C ⊓ Q) ≤ N ⊓ g.image Q := by grw [← old n, le]
  have good : g.image (C ⊓ (B ⊔ J) ⊓ Q) ≤ B ⊔ N ⊓ g.image (J ⊓ Q) := by
    grw [le, inf_right_comm, kernel_inf_sup n ob (by sites) j, Lin.Map.image_sup, old (by sites), inf_comm N (_ ⊓ _), image_inf (by sites) (by sites), inf_comm Q]
    order
  have sub : g.image (C ⊓ (B ⊔ J) ⊓ Q) ≤ g.image (C ⊓ Q) := g.image_mono (by order)
  have gap : exc (g.image (C ⊓ Q)) B - exc (g.image (C ⊓ (B ⊔ J) ⊓ Q)) B ≤ η * exc N B * rk Q := by
    grw [← small, excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, rank (by sites), rank (by sites)]; linarith [rk_mono (inf_le_inf_right B sub)]
  have n0 := exc_nonneg N B
  have first := total_mono (e := e) (l := L) good fun x => exp_nonneg (t * x)
  have second := total_mono (e := e) (l := L) source fun x => exp_nonneg (2 * t * x)
  grw [f.total_sup eb.ge, prod t (by sites), one] at first
  grw [prod _ (by sites), two] at second
  have sq x : exp (t * x) ^ 2 = exp (2 * t * x) := by rw [← exp_nat_mul]; simp [mul_assoc]
  have cs := total_sub_le (e := e) (l := L) sub fun x => exp (t * x)
  simp only [all, sq] at cs
  replace cs := cs.trans (sqrt_le_sqrt (mul_le_mul gap second (total_nonneg fun _ => exp_nonneg _) (mul_nonneg ((exc_nonneg ..).trans small) q0.le)))
  rw [show η * exc N B * rk Q * (exc N B * exp (2 * t * μ) * (m₂ * rk Q)) = (exc N B * rk Q * exp (t * μ)) ^ 2 * (η * m₂) by rw [← sq]; ring,
    sqrt_mul (sq_nonneg _), sqrt_sq (by positivity)] at cs
  calc _ ≤ exp (t * μ) * (m + √(η * m₂)) * exc N B * rk Q := by linarith
    _ = _ := by rw [share]; field_simp

end Transport

variable {K F : RankTwoForms.Ground} {e : K.Hom F}

theorem Blade.meanWall {V X C} {t m m₂ μ η : ℝ} {j : ℕ} (b : Blade e V t m m₂) (p : 0 < t) (w : Wall e μ X) (c : Sys.IsCut F.S.V.const V j η C X)
    (r : 0 < C.rank) : F.S.Fixed C ∧ ∃ Y, F.S.cls Y = F.S.cls C ∧ MeanWall e (μ + Real.log ((m ^ j + √(η * m₂ ^ j)) * X.rank / C.rank) / t) Y := by
  obtain ⟨J, C, N, B, k, c, rfl, rfl⟩ := c
  obtain ⟨_, A, -, a, s, -, eq⟩ := w
  obtain ⟨σ, -, eq⟩ := sys_eq_iff.1 eq
  obtain rfl : Fun.map e.emb (perm σ A) = B := by simpa using eq
  replace a : K.S.V.Subsheaf (perm σ A) := by simpa
  have sb := subsheaf_change e a
  obtain ⟨d⟩ := Transport.edge_knife b k .univ
  simp only [Sys.rank_sys, Finset.card_fin] at r d ⊢
  obtain ⟨R, -, le, -, small⟩ := c.rel
  refine ⟨fixed_sys.2 ⟨c.const, sb.1, r, Class.inf _ (subsheaf_const c.const) sb⟩, d.meanWall p a (fun Y y l _ => ?_) c.const c.le (by sites [c.source])
    (by sites [c.kernel]) r ((Transport.excess_sup_finset_inf_le_sum c.kernel _).trans (le_trans (by gcongr; exact le _) small))⟩
  simpa [← poles_eq_chern] using s (Y := perm σ⁻¹ Y) (by simpa) (by simpa using (perm σ⁻¹).mono l) le_top

end SteinbergRankThree.Descent.Walls
