import Gln.GaussianModel.SteinbergForms.Cycles.Splitting.SplittingFormula
import Gln.GaussianModel.SteinbergForms.Cycles.LineBundles
import Gln.GaussianModel.SteinbergForms.Minors.Modules.Flat.DiagonalSums

noncomputable section
namespace SteinbergForms.Cycle.Split
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Finset

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : DimGroup} {P J E : Type} [MulAction G P] [Fintype J] [Fintype E] {ε δ η t : ℝ}
  {U V R : Set Site} {k : SubField Ω} {C C' c c' : Ω.Sub Unit} {S : Variety Ω G P}
set_option linter.unusedSectionVars false

theorem exists_rk_zone (h : k.Rich) (u : ¬U.Countable) (a : 0 ≤ t) (b : t ≤ 1) : ∃ c : Ω.Sub Unit, zone k U c ∧ rk c = t := by
  obtain ⟨c, m, -, -, e⟩ := h.exists_between (N := (⊤ : Ω.Sub Unit)) (t := t) (Class.bot _) (Class.top _) bot_le (by rwa [rk_bot]) (by simpa)
  obtain ⟨T, t, o⟩ := exists_on c
  obtain ⟨g, -, l⟩ := exists_perm_into u Set.countable_empty t (by simp)
  exact ⟨perm g c, ⟨k.perm_mem g m, On.mono (On.image o g) l⟩, by simpa⟩

theorem exists_rescale (h : k.Rich) (u : U.Countable) (v : V.Countable) (r : R.Countable) (a : zone k Uᶜ C) (a' : zone k Vᶜ C') (b : zone k Uᶜ c)
    (b' : zone k Vᶜ c') (p : 0 < t) (l : t * rk C ≤ rk c) (l' : rk c' ≤ t * rk C') : ∃ Φ : Ω.Map Unit Unit →+ Ω.Map Unit Unit, ∀ f,
      (∀ T ⊆ U ∩ V, (zone k Tᶜ).HasMap f → (zone k Tᶜ).HasMap (Φ f)) ∧ (∀ K ≥ k, K.HasMap f → K.HasMap (Φ f)) ∧ (Φ f).range ≤ c' ∧
        ∀ {X Y}, On R f.graph → On U X → On V Y → exc ((Φ f).image X) Y ≤ t * exc (f.image (C ⊓ X)) Y ∧
          exc (c' ⊓ Y) ((Φ f).image (c ⊓ X)) ≤ t * exc (C' ⊓ Y) (f.image (C ⊓ X)) := by
  obtain ⟨n, lt⟩ := exists_nat_gt t
  have pos := p.trans lt
  obtain ⟨A, ca, oa⟩ := exists_on C; obtain ⟨B, cb, ob⟩ := exists_on C'
  obtain ⟨Q, ⟨m, q⟩, e⟩ := exists_rk_zone h (not_countable_compl (u.union (v.union (r.union (ca.union cb))))) (div_pos p pos).le ((div_le_one pos).2 lt.le)
  have rank {X : Ω.Sub Unit} (i : Indep X Q) : rk ((X ⊓ Q).pow (Fin n × Unit)) = t * rk X := by simp [i.rk_inf, e]; field_simp
  have err {X Y : Ω.Sub Unit} (i : Indep X Q) (j : Indep Y Q) : exc ((X ⊓ Q).pow (Fin n × Unit)) ((Y ⊓ Q).pow _) = t * exc X Y := by
    rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, ← pow_inf', ← inf_inf_distrib_right, rank i, rank (i.inf_left j), mul_sub]
  obtain ⟨x, cx, rx, ex⟩ := exists_map_onto h (not_countable_compl u) b (Class.pow _ (Class.inf _ a ⟨m, by sites⟩)) ((rank (by sites)).trans_le l)
  obtain ⟨y, cy, ry, ey⟩ := exists_map_onto h (not_countable_compl v) (Class.pow _ (Class.inf _ a' ⟨m, by sites⟩)) b' (l'.trans (rank (by sites)).ge)
  refine ⟨.mk' (fun f => y.comp ((f.right (Fin n)).comp x)) fun f g => by ext1; simp [← map_add]; rfl, fun f => ?_⟩
  have img (X) : (f.right (Fin n)).image (pow _ X) = (f.image X).pow _ := by
    have (X : Ω.Sub Unit) : X.pow (Fin n × Unit) = X.right _ := by ext; simp [Unique.forall_iff]
    simp [this]
  simp only [AddMonoidHom.mk'_apply, Lin.Map.range, Lin.Map.image_comp, Set.subset_inter_iff]
  refine ⟨fun T l z => (cy.mono (zone_mono (Set.compl_subset_compl.2 l.2))).comp (z.right.comp (cx.mono (zone_mono (Set.compl_subset_compl.2 l.1)))),
    fun K l z => .comp (l cy.1) (z.right.comp (l cx.1)), (y.image_mono le_top).trans ry, fun {X Y} o i j => ?_⟩
  have ox : On _ _ := cx.2; have oy : On _ _ := cy.2; have oc : On _ _ := b.2; have oc' : On _ _ := a'.2
  have ex' : x.image (c ⊓ X) = (C ⊓ X ⊓ Q).pow _ := by simpa [ex, ← pow_inf', inf_right_comm C Q] using image_inf_pow (f := x) (A := c) (Q := X) (by sites) (by sites)
  have ey' : y.image ((C' ⊓ Y ⊓ Q).pow _) = c' ⊓ Y := by rw [inf_right_comm, pow_inf', image_inf_pow (by sites) (by sites), ey, pow_unit]
  have mid : (f.right (Fin n)).image (x.image (c ⊓ X)) = (f.image (C ⊓ X) ⊓ Q).pow _ := by rw [ex', img, image_inf (B := Q) (by sites) (by sites)]
  rw [← err (by sites) (by sites), ← err (by sites) (by sites), ← mid, ← ey']
  refine ⟨.trans (excess_mono₃ (y.image_mono (Lin.Map.image_mono _ ?_)) ?_) (y.excess_image_le₄ ..), y.excess_image_le₄ ..⟩
  · rw [ex', inf_right_comm, pow_inf']; simpa only [top_inf_eq, pow_unit] using (image_pow_le (f := x) (Q := X) (by sites) ⊤).trans (inf_le_inf_right _ rx)
  · rw [inf_comm, pow_inf']; simpa using (image_pow_le (f := y) (Q := Y) (by sites) _).trans inf_le_right

theorem exists_projection (h : k.Rich) (T : Tuple Ω G P J) (m : ∀ j, k (T.frame j).space) (u : U.Countable) : ∃ e : Ω.Map Unit Unit,
    (zone k (U \ T.sites)ᶜ).HasMap e ∧ (∀ x, e x ∈ T.space) ∧ (∀ x ∈ T.space, e x = x) ∧
      ∀ {X}, On U X → (∀ j, X ≤ (T.frame j).space ∨ On (T.frame j).sitesᶜ X) → ∀ x ∈ X, e x ∈ X := by
  unfold Tuple.space
  induction (univ : Finset J) using cons_induction with
  | empty => exact ⟨1, .one, by simp⟩
  | cons j s n ih =>
    obtain ⟨e, c, a, b, d⟩ := ih
    obtain ⟨p, z, x, y⟩ := (roomy_zone h (not_countable_compl ((u.union T.countable).mono (Set.sdiff_subset (t := (T.frame j).sites))))).exists_proj
      ⟨m j, by sites [(T.frame j).on_space]⟩
    have o : On _ _ := z.2
    refine ⟨p * e, .comp (z.mono (zone_mono (by sites [T.subset_sites j]))) c, ?_⟩
    simp only [inf_cons, Lin.Map.mul_apply, Lin.Sub.mem_inf]
    refine ⟨fun v => ⟨x _, mem_finsetInf.2 fun i l => apply_mem ?_ (mem_finsetInf.1 (a v) i l)⟩, fun v l => by rw [b v l.2, y v l.1], fun {X} q l v i => ?_⟩
    · sites [(T.frame i).on_space, T.subset_sites i, T.disjoint (ne_of_mem_of_not_mem l n)]
    have := d q l v i
    rcases l j with l | l; exacts [(y _ (l this)).symm ▸ this, apply_mem (by sites) this]

variable {T M Z : Frame Ω G P} {L : J → Frame Ω G P} {α : J → Cell G} {cells : Finset (Cell G)} {θ : Ω.Map Unit Unit}

variable (S k R T L α M c c' cells ε θ) in
structure Joins : Prop where
  mem : (zone k Rᶜ).HasMap θ
  range : θ.range ≤ c' ⊓ M.space
  onto : c' ⊓ M.space ≤ θ.image (c ⊓ (T.space ⊓ Stars.spaces L))
  ties : rk (θ.image (Stars.starRelations T L α)) ≤ ε * rk c'
  kernels (j x) : ∀ ψ ∈ cells, S.Fits (Option.elim' T L j) ψ → exc (θ.image ((Option.elim' T L j).K x ψ)) (M.K x ψ) ≤ ε * rk c'

theorem Joins.mono (h : Joins ε R k c c' S T M L α cells θ) {s} (l : s ⊆ cells) (e : ε ≤ δ) : Joins δ R k c c' S T M L α s θ :=
  have e := mul_le_mul_of_nonneg_right e (rk_nonneg c')
  { h with ties := h.ties.trans e, kernels j x ψ m f := (h.kernels j x ψ (l m) f).trans e }

variable {F : S.Ground} (fam : S.IsFamily (Option.elim' T L)) (mem : ∀ j, Option.elim' T L j ∈ F.frames) (m : M ∈ F.frames)
include fam mem m

theorem exists_joins (h : F.Merge T L α M cells (ε / M.unit)) (r : R.Countable) (u : U.Countable) (sub : ∀ j, (Option.elim' T L j).sites ⊆ U)
    (d : Disjoint R (U ∪ M.sites)) (z : zone F.const (R ∪ U)ᶜ c) (z' : zone F.const (R ∪ M.sites)ᶜ c') (p : 0 < rk c')
    (e : rk c * (T.unit * Stars.jets L α) = rk c' * M.unit) : ∃ θ, Joins ε R F.const c c' S T M L α cells θ := by
  let N : Tuple Ω G P (Option J) := ⟨_, fam.sites⟩
  have top : N.space = T.space ⊓ Stars.spaces L := by ext; simp [N, Tuple.space, Stars.spaces, Option.forall]
  have sites : N.sites = T.sites ∪ ⋃ j, (L j).sites := Set.iUnion_option _
  have sub : N.sites ⊆ U := N.sites_subset.2 sub
  obtain ⟨A, la, ca, oa⟩ := On.exists_countable (sites ▸ h.off.1)
  obtain ⟨π, ⟨cπ, oπ⟩, into, fix, keep⟩ := exists_projection F.rich N (fun j => F.const_space (mem j)) (ca.union N.countable)
  obtain ⟨B, cb, ob⟩ := exists_on (h.θ.comp π).graph
  have := h.pos; have := M.unit_pos; have oc : On _ _ := z.2; have oc' : On _ _ := z'.2
  obtain ⟨Φ, H⟩ := exists_rescale F.rich N.countable M.countable cb ⟨h.const.1, On.mono oa la⟩ ⟨h.const.2.1, h.off.2⟩ (c := c) (c' := c') ⟨z.1, by sites⟩
    ⟨z'.1, by sites⟩ (div_pos p h.pos) (le_of_eq (by have := h.rk_eq; field_simp; apply mul_right_cancel₀ M.unit_pos.ne'; grind only)) (by field_simp; rfl)
  obtain ⟨-, const, range, err⟩ := H (h.θ.comp π)
  have img {X} (o : On N.sites X) (l : ∀ j, X ≤ (N.frame j).space ∨ On (N.frame j).sitesᶜ X) : π.image X ≤ X :=
    Lin.Map.image_le_iff.2 fun x i => Lin.Map.mem_preimage.2 (keep (On.inr o) l x i)
  have le {X} (l : π.image X ≤ X) : (h.θ.comp π).image (h.C ⊓ X) ≤ h.θ.image (h.C ⊓ T.space ⊓ Stars.spaces L ⊓ X) := by
    rw [Lin.Map.image_comp, inf_assoc h.C, ← top]
    exact h.θ.image_mono (le_inf (le_inf ((π.image_mono inf_le_left).trans (image_le_self (by sites)))
      (Lin.Map.image_le_iff.2 fun x _ => Lin.Map.mem_preimage.2 (into x))) ((π.image_mono inf_le_right).trans l))
  obtain ⟨D, ld, cd, od⟩ := On.exists_countable oc; obtain ⟨D', ld', cd', od'⟩ := On.exists_countable oc'
  obtain ⟨θ, zone, -, eq⟩ := exists_move_map (const _ le_rfl (.comp h.const.2.2 cπ)) (not_countable_compl r) ((N.countable.union M.countable).union (cd.union cd'))
    (by sites)
  have key {X Y δ} (x : On N.sites X) (y : On M.sites Y) (l : π.image X ≤ X)
      (b : exc (h.θ.image (h.C ⊓ T.space ⊓ Stars.spaces L ⊓ X)) Y ≤ δ / M.unit * (rk h.C' * M.unit)) : exc (θ.image X) Y ≤ δ * rk c' := by
    grw [(eq (On.inl (On.inl x)) (On.inl (On.inr y))).1, (err ob x y).1, le l, b]; field_simp; rfl
  have plain {X : Ω.Sub Unit} (j) (o : On (N.frame j).sites X) {i} (n : i ≠ j) := On.compl o (N.disjoint n)
  refine ⟨θ, zone, le_inf ?_ (excess_eq_zero₂.1 (le_antisymm ?_ (by simp))), excess_eq_zero₂.1 (le_antisymm ?_ (by simp)), ?_, fun j x ψ a b => ?_⟩
  · rwa [← excess_eq_zero₂, (eq (Class.top _) (On.inr (On.inr od'))).1, excess_eq_zero₂]
  · simpa using key (δ := 0) (Class.top _) M.on_space le_top (by simp [h.onto, excess_eq_zero₂.2])
  · rw [← top, (eq (by sites [N.on_space]) (by sites [M.on_space])).2]
    refine (err ob N.on_space M.on_space).2.trans (le_of_eq (mul_eq_zero_of_right _ (excess_eq_zero₂.2 ?_)))
    rw [← h.onto, Lin.Map.image_comp, inf_assoc, ← top]
    exact h.θ.image_mono fun x l => Lin.Map.mem_image.2 ⟨x, l, fix x l.2⟩
  · have o (j) : On N.sites (T.D (L j) (α j)) := Minors.Modules.on_D (N.subset_sites none) (N.subset_sites (some j))
    rw [← excess_bot₂]
    refine key (Class.finsetSup _ fun j _ => o j) (Class.bot _) (Lin.Map.image_le_iff.2 <| Finset.sup_le fun j l => Lin.Map.image_le_iff.1 <|
      le_sup_of_le l <| img (o j) fun i => ?_) (by simpa using h.ties)
    by_cases n : i = none ∨ i = some j
    · rcases n with rfl | rfl <;> simp [N]
    exact .inr (On.compl (T.on_D ..) ((N.disjoint (not_or.1 n).1).union_right (N.disjoint (not_or.1 n).2)))
  have o := On.mono ((N.frame j).on_K x ψ) (N.subset_sites j)
  exact key o (M.on_K ..) (img o fun i => (eq_or_ne i j).imp (by rintro rfl; exact Frame.K_le ..) (plain j (Frame.on_K ..)))
    ((excess_mono₃ le_rfl inf_le_right).trans ((excess_le_dist₂ ..).trans (h.kernels j x ψ a b)))

omit fam mem m in
theorem nearly_box {x A B} (o : On Z.sitesᶜ θ.graph) (r : θ.range ≤ M.space) (h : exc (θ.image (T.K x B)) (M.K x B) ≤ ε) :
    Nearly ε fun y => y ∈ Z.K x A ⊔ Z.space ⊓ T.K x B → θ y ∈ Z.box M x A B :=
  ((nearly_image h).lift 1 (Z.space ⊓ T.K x B) (Z.K x A)).mono fun y p l => by
    obtain ⟨u, a, b⟩ := mem_sup_iff.1 l
    obtain ⟨u, a, b, p⟩ := p u a b
    exact mem_sup_iff.2 ⟨θ u, ⟨apply_mem (On.indep_compl Z.on_space o).symm a.1, p a.2⟩,
      map_sub θ y u ▸ ⟨apply_mem (On.indep_compl (Z.on_K ..) o).symm b, apply_mem_of_range r _⟩⟩

theorem thin_joins [S.Smooth] (w : M.width = T.width + ∑ j, (L j).width) (r : R.Countable) (u : U.Countable) (sub : ∀ j, (Option.elim' T L j).sites ⊆ U)
    (d : Disjoint R (U ∪ M.sites)) (cells) (Z : E → Frame Ω G P) (v : E → Option J) (ψ : E → Cell G)
    (z : ∀ e, (Z e).sites ⊆ R ∧ S.bound • (ψ e).peak ≤ (Option.elim' T L (v e)).width) (p : 0 < ε) :
    ∀ᶠ α in Filter.pi fun _ : J => G.thin, ∀ c c', zone F.const (R ∪ U)ᶜ c → zone F.const (R ∪ M.sites)ᶜ c' → 0 < rk c' →
      rk c * (T.unit * Stars.jets L α) = rk c' * M.unit → ∃ θ, Joins ε R F.const c c' S T M L α cells θ ∧
        ∀ e, exc (θ.image ((Option.elim' T L (v e)).D (Z e) (ψ e))) (M.D (Z e) (ψ e)) ≤ ε * rk c' := by
  classical
  have dis (e) : Disjoint (Z e).sites M.sites := d.mono (z e).1 (by simp)
  choose s cuts using fun e => Minors.Modules.exists_small_boxes (dis e) (ψ e).star S.nhd_mem (half_pos p)
  obtain ⟨δ, pos, le, small⟩ : ∃ δ > 0, δ ≤ ε ∧ ∀ e, #(s e) * δ ≤ ε / 2 := Eventually.exists_gt <| (eventually_le_nhds p).and <| eventually_all.2 fun e =>
    (Continuous.tendsto' (by fun_prop) 0 0 (by simp)).eventually_le_const (half_pos p)
  filter_upwards [F.thin_merge fam mem m w (cells ∪ univ.biUnion fun e => (s e).image (·.1.2.2)) (div_pos pos M.unit_pos)] with α h c c' a a' q e
  obtain ⟨θ, h⟩ := exists_joins fam mem m h.some r u sub d a a' q e
  refine ⟨θ, h.mono subset_union_left le, fun e => ?_⟩
  have o : On (Z e).sitesᶜ θ.graph := On.mono h.mem.2 (Set.compl_subset_compl.2 (z e).1)
  have cut := mul_le_mul_of_nonneg_right (cuts e) q.le
  rw [← excess_inf_eq_mul_rank (Class.inf _ (Class.inf _ (On.inl (Z e).on_space) (On.inr M.on_space)) (Class.finsetInf _ fun _ _ => Frame.on_box ..)) (Frame.on_D ..)
    (On.mono a'.2 (by grw [(z e).1])), Frame.D_star] at cut
  refine (((Nearly.sum (s e) fun b l => nearly_box (A := b.1.2.1) o (h.range.trans inf_le_right) (h.kernels (v e) b.1.1 b.1.2.2
    (mem_union_right _ (mem_biUnion.2 ⟨e, mem_univ _, mem_image_of_mem _ l⟩)) ⟨F.subset (mem _), b.2.2.1,
      (smul_le_smul_of_nonneg_left (by simpa using b.2.2.2) S.bound_pos.le).trans (z e).2⟩)).and ((nearly cut).comp θ)).le
        (by rw [Finset.sum_const, nsmul_eq_mul]; nlinarith [small e])).excess_image_le_of_nearly fun y l ⟨p, q⟩ => ?_
  refine q ⟨?_, (apply_mem_of_range h.range y).1⟩
  exact Lin.Sub.mem_inf.2 ⟨⟨apply_mem (On.indep_compl (Z e).on_space o).symm (Frame.D_le_right _ _ _ l), (apply_mem_of_range h.range y).2⟩, mem_finsetInf.2 fun b i =>
    p b i (mem_of l ((Frame.D_star ..).ge.trans ((Frame.D_le_box _ _ _ b.2.1).trans (sup_le_sup_right inf_le_left _))))⟩

end SteinbergForms.Cycle.Split
