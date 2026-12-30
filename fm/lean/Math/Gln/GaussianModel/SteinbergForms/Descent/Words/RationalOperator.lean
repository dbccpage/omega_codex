import Gln.GaussianModel.SteinbergForms.Minors.Modules.Flat.SplittingOperator

namespace SteinbergForms.Minors.Modules.Rational
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Finset

variable {Ω : Lin} [Tensor Ω] {G : DimGroup} {P ι κ κ' : Type} [MulAction G P] [Fintype ι] [Fintype κ] [Fintype κ'] {R Q U : Set Site}
  {X Z C : Ω.Sub Unit} {f : Ω.Map Unit Unit} {ε v : ℝ}

variable [Complete Ω] [IsRich Ω] {S : Variety Ω G P} {F : S.Ground} {Y : Sheaf Ω G P ι} {M B : Tuple Ω G P ι} {T : ι → Frame Ω G P}

theorem exists_off {cells} (s : Y.Splitting F v ε cells) (y : Y.LiesOn U) (u : U.Countable) (c : R.Countable)
    (m : Disjoint U (s.M.sites ∪ s.M'.sites)) (d : Disjoint R (U ∪ (s.M.sites ∪ s.M'.sites))) :
    ∃ t : Y.Splitting F v ε cells, t.M = s.M ∧ t.M' = s.M' ∧ On Rᶜ t.p.graph ∧ On (R ∪ U)ᶜ t.φ.graph ∧ On (R ∪ U)ᶜ t.C ∧ On (R ∪ U)ᶜ t.C' := by
  obtain ⟨A, a, o⟩ := exists_on (s.p.graph.prod (s.φ.graph.prod (s.C.prod s.C')))
  simp only [on_prod] at o
  obtain ⟨g, f, e⟩ := exists_perm_disjoint (S := U \ s.sites ∪ (s.M.sites ∪ s.M'.sites)) (A := R ∪ U ∩ s.sites)
    ((u.mono Set.sdiff_subset).union (s.M.countable.union s.M'.countable)) a (c.union (u.mono Set.inter_subset_left)) (by sites)
  have fix {T : Tuple Ω G P ι} (l : T.sites ⊆ s.M.sites ∪ s.M'.sites) : T.move g = T :=
    Tuple.ext (funext fun i => Frame.move_eq_self _ fun x h => f x (.inr (l (T.subset_sites i h))))
  have k {κ : Type} [Finite κ] {X : Ω.Sub κ} (a : On A X) (b : On s.sites X) : On (R ∪ U)ᶜ (perm g X) := On.mono (On.image (On.inter a b) g) <| by
    rintro _ ⟨x, ⟨p, q⟩, rfl⟩ h
    exact e.notMem_of_mem_right ⟨x, p, rfl⟩ (h.imp_right fun h => ⟨h, by_contra fun n => n ((g.injective (f _ (.inl ⟨h, n⟩))).symm ▸ q)⟩)
  have a : (s.move g).M = s.M := fix (by simp); have b : (s.move g).M' = s.M' := fix (by simp)
  generalize s.M = M at a ⊢; generalize s.M' = B at b ⊢
  rw [← (y.inter s.apart).move_eq fun x h => f x (.inl h)]
  exact ⟨s.move g, a, b, by rw [Sheaf.Splitting.move_p, ← Hom.map_graph]; exact On.mono (On.image o.1 g) (by sites),
    by rw [Sheaf.Splitting.move_φ, ← Hom.map_graph]; exact k o.2.1 s.lies.2.2.2, k o.2.2.1 (On.mono s.lies.2.1 Set.sdiff_subset),
    k o.2.2.2 (On.mono s.lies.2.2.1 Set.sdiff_subset)⟩

theorem exists_section_off (c : Q.Countable) {f : Ω.Map Unit κ} (o : On Qᶜ f.graph) (x : On Qᶜ X) (kf : F.const f.graph) (kx : F.const X) :
    ∃ s : Ω.Map κ Unit, F.const s.graph ∧ On Qᶜ s.graph ∧ s.range ≤ X ∧ ∀ y ∈ f.image X, f (s y) = y := by
  obtain ⟨s, ks, l, e⟩ : ∃ s : Ω.Map κ Unit, F.const s.graph ∧ s.range ≤ X ∧ (1 - f.comp s).image (f.image X) ≤ ⊥ := by
    obtain ⟨C, k, l, z, e, -⟩ := F.rich.exists_compl_in (le_baseConstantPart (Class.HasMap.preimage kf (Class.bot _))) kx
    have m {y x} : (f.graph ⊓ C.comap .fst).relSymm.Rel y x ↔ f x = y ∧ x ∈ C := by rw [rel_relSymm, ← Lin.Map.rel_graph]; simp [Lin.Sub.Rel]
    obtain ⟨s, a, b, r⟩ := F.rich.exists_extension (R := (f.graph ⊓ C.comap .fst).relSymm) (Class.relSymm _ (Class.inf _ kf (Class.comap _ k)))
      (le_bot_iff.1 fun x h => z.le ((m.1 (mem_comap_inr.1 h)).imp_left fun e => by simpa using e))
    refine ⟨s, a, r ▸ fun x h => l (m.1 (mem_map_snd.1 h).choose_spec).2, Lin.Map.image_le_iff.2 (Lin.Map.image_le_iff.2 (e.ge.trans (sup_le
      (fun x h => by simp [show f x = 0 by simpa using h.1]) fun x h => by simp [Lin.Map.rel_graph.1 (b (m.2 ⟨rfl, h⟩))])))⟩
  obtain ⟨A, a, on⟩ := exists_on s.graph
  obtain ⟨B, sub, b, k⟩ := On.exists_countable (Class.prod _ o x)
  obtain ⟨g, fix, d⟩ := exists_perm_disjoint b a c (Set.subset_compl_iff_disjoint_left.1 sub)
  rw [on_prod] at k
  have p : (perm g).onMap f = f := Lin.Map.graph_injective (by rw [← Hom.map_graph]; exact On.fixed k.1 fix)
  refine ⟨(perm g).onMap s, by rw [← Hom.map_graph]; exact F.const.perm_mem _ ks,
    by rw [← Hom.map_graph]; exact On.mono (On.image on g) d.subset_compl_left,
    by simpa [Lin.Map.range, On.fixed k.2 fix] using (perm g).mono l, fun y m => ?_⟩
  have : (1 - f.comp ((perm g).onMap s)).image (f.image X) ≤ ⊥ := by simpa [p, On.fixed k.2 fix] using (perm g).mono e
  exact (sub_eq_zero.1 (mem_bot.1 (this (Lin.Map.mem_image.2 ⟨y, m, rfl⟩)))).symm

theorem exists_cancel (c : Q.Countable) (o : On Qᶜ C) (p : 0 < rk C) (l : R ⊆ Q) (r : On Rᶜ f.graph) (kf : F.const f.graph) (kc : F.const C) :
    ∃ g : Ω.Map Unit Unit, F.const g.graph ∧ On Rᶜ g.graph ∧
    ∀ ⦃X Z⦄, On Q X → On Q Z → exc (g.image X) Z ≤ exc (f.image (C ⊓ X)) Z / rk C ∧ exc ((1 - g).image X) Z ≤ exc ((1 - f).image (C ⊓ X)) Z / rk C := by
  obtain ⟨A, a, on⟩ := exists_on f.graph
  obtain ⟨B, sub, b, k⟩ := On.exists_countable o
  obtain ⟨e, ke, d⟩ := F.rich.exists_cancel (le_baseConstantPart (Class.bot _)) kc (Copying.rk_pos.1 p).bot_lt b (Class.bot _) k (c.union a)
  have ψ : On Qᶜ e.ψ.graph := by sites [e.on_ψ]
  obtain ⟨s, ks, os, -, inv⟩ := exists_section_off c ψ (Class.top _) ke.1 (Class.top _)
  replace inv (x) : s (e.ψ x) = x := sub_eq_zero.1 (mem_bot.1 (e.injective.le (by simp [inv _ (Lin.Map.mem_image.2 ⟨x, mem_top, rfl⟩)])))
  let g (f : Ω.Map Unit Unit) := s.comp (.comp (.ofMat (.pull (·, ()))) ((f.right (Fin e.n)).comp (.comp (.ofMat (.pull Prod.fst)) e.ψ)))
  have app (f x) : g f x = s fun i => f (fun _ => e.ψ x i) () := by simp [g]
  have key {f : Ω.Map Unit Unit} (on : On A f.graph) ⦃X Z⦄ (x : On Q X) (z : On Q Z) : exc ((g f).image X) Z ≤ exc (f.image (C ⊓ X)) Z / rk C := by
    refine (excess_mono₃ (c := s.image ((e.Q ⊓ f.image (C ⊓ X)).pow _)) (Lin.Map.image_le_iff.2 fun y m => ?_)
      (by simpa using image_pow_le (On.indep_compl z os).symm)).trans ((s.excess_image_le₄ ..).trans ?_)
    · refine Lin.Map.mem_preimage.2 (Lin.Map.mem_image.2 ⟨_, Lin.Sub.mem_pow.2 fun i => ?_, (app ..).symm⟩)
      have a := Lin.Sub.mem_pow.1 ((le_sup_left.trans e.range.le) (Lin.Map.mem_image.2 ⟨y, mem_top, rfl⟩)) i
      rw [bot_sup_eq] at a
      exact ⟨image_le_of_off on e.on_Q (by sites) (Lin.Map.mem_image.2 ⟨_, a.2, rfl⟩), Lin.Map.mem_image.2
        ⟨_, ⟨a.1, Lin.Sub.mem_pow.1 (image_pow_le (On.indep_compl x ψ).symm (Lin.Map.mem_image.2 ⟨y, by simpa, rfl⟩)) i⟩, rfl⟩⟩
    have := e.scale
    rw [excess_pow, excess_inf_eq_rank_mul (Q := e.newᶜ) (by sites [e.on_Q]) (by sites) (by sites), le_div_iff₀ p]
    simp only [rk_bot, sub_zero, Nat.card_fin] at this ⊢; linear_combination exc (f.image (C ⊓ X)) Z * this
  refine ⟨g f, Class.HasMap.comp ks (.comp (.ofMat _) (.comp (Class.HasMap.right kf) (.comp (.ofMat _) ke.1))), ?_, fun X Z x z => ⟨key on x z, ?_⟩⟩
  · have l := Set.compl_subset_compl.2 l
    exact Class.HasMap.comp (On.mono os l) (.comp (.ofMat _) (.comp (Class.HasMap.right r) (.comp (.ofMat _) (On.mono ψ l))))
  rw [show 1 - g f = g (1 - f) from DFunLike.ext _ _ fun x => (congr($((inv x).symm) - $(app f x)).trans (map_sub s ..).symm).trans (app (1 - f) x).symm]
  exact key (Class.HasMap.sub .one on) x z

theorem exists_lift' (split : ∀ ε > 0, ∀ cells, ∃ s : Y.Splitting F v ε cells, s.M = M ∧ s.M' = B) (y : Y.LiesOn U) (u : U.Countable)
    (c : R.Countable) (m : Disjoint U (M.sites ∪ B.sites)) (d : Disjoint R (U ∪ (M.sites ∪ B.sites))) (t : ∀ i, (T i).sites ⊆ R) {α : ι → Cell G}
    (fit : ∀ i, S.Fits (M.frame i) (α i) ∧ S.Fits (B.frame i) (α i)) (p : 0 < ε) :
    ∃ q : Ω.Map Unit Unit, F.const q.graph ∧ On Rᶜ q.graph ∧ (1 - q).image (B.space ⊓ Y.space) ≤ Y.null B id 1 ∧ ∀ X ≤ Y.space, On (R ∪ U) X → ∀ Z, On R Z →
      exc (q.image (B.space ⊓ X)) (Z ⊔ hangs T B α) ≤ v * B.unit / M.unit * exc (M.space ⊓ X) (rels Y M ⊔ (Z ⊔ hangs T M α)) + ε := by
  classical
  obtain ⟨η, η0, small⟩ := exists_pos_mul_lt (half_pos p) (Fintype.card ι)
  choose b near using fun i => exists_small_boxes (Z := T i) (T := B.frame i) (by sites [t i, B.subset_sites i]) (α i) S.nhd_mem η0
  obtain ⟨δ, δ0, tiny⟩ := exists_pos_mul_lt (half_pos p) ((∑ i, #(b i) : ℝ) * ((1 + Y.unit) * B.unit) + Y.unit * B.unit)
  obtain ⟨s, rfl, rfl, op, oφ, oC, oC'⟩ : ∃ s : Y.Splitting F v δ (univ.sup fun i => (b i).image (·.1.2.2)), s.M = M ∧ s.M' = B ∧
      On Rᶜ s.p.graph ∧ On (R ∪ U)ᶜ s.φ.graph ∧ On (R ∪ U)ᶜ s.C ∧ On (R ∪ U)ᶜ s.C' := by
    obtain ⟨s, rfl, rfl⟩ := split δ δ0 (univ.sup fun i => (b i).image (·.1.2.2)); exact exists_off s y u c m d
  obtain ⟨-, lC, lC', -⟩ := s.lies
  have oM := s.M.on_space; have oB := s.M'.on_space; have oY := y.space
  obtain ⟨σ, kσ, oσ, range, inv⟩ := exists_section_off (X := s.C ⊓ s.M.space) (c.union u) oφ (by sites) s.const.2.2.1
    (Class.inf _ s.const.1 (s.M.const_space s.within.1.mem))
  have into {X x} (o : On (R ∪ U) X) (m : x ∈ X) : σ x ∈ s.C ⊓ s.M.space ⊓ X :=
    ⟨range (Lin.Map.mem_image.2 ⟨x, mem_top, rfl⟩), image_le_of_off oσ o disjoint_compl_left (Lin.Map.mem_image.2 ⟨x, m, rfl⟩)⟩
  obtain ⟨g, kg, og, h⟩ := exists_cancel (C := s.C') (f := s.p.comp σ) ((c.union u).union s.M'.countable) (by sites) s.pos (by sites)
    (Class.HasMap.comp op (On.mono oσ (by sites))) (Class.HasMap.comp s.const.2.2.2 kσ) s.const.2.1
  refine ⟨1 - g, Class.HasMap.sub .one kg, Class.HasMap.sub .one og, ?_, fun X x oX Z oZ => ?_⟩
  · rw [sub_sub_cancel, ← excess_eq_zero₂]
    refine (exc_nonneg ..).antisymm' ((h (by sites) (On.mono (y.null ..) (by sites))).1.trans ?_)
    rw [excess_eq_zero₂.2 ((Lin.Map.image_le_iff (f := s.p.comp σ)).2 fun x (m : x ∈ s.C' ⊓ (s.M'.space ⊓ Y.space)) =>
      Lin.Map.mem_preimage.2 (s.into (Lin.Map.mem_image.2 ⟨_, into (On.inr oY) m.2.2, rfl⟩)).2), zero_div]
  refine (h (by sites) (Class.sup _ (by sites) (Class.finsetSup _ fun i _ => on_D ((t i).trans (by sites)) ((s.M'.subset_sites i).trans (by sites))))).2.trans ((div_le_iff₀ s.pos).2 ?_)
  refine le_trans (excess_mono₃ (c := (s.φ - s.p).image (s.C ⊓ (s.M.space ⊓ X))) (Lin.Map.image_le_iff.2 fun x m => Lin.Map.mem_preimage.2 <| Lin.Map.mem_image.2
    ⟨_, (inf_assoc s.C _ X).le (into oX m.2.2), congrArg (· - s.p (σ x)) (inv x (s.onto.ge ⟨m.1, m.2.1⟩))⟩) le_rfl) ?_
  have far := Class.HasMap.sub (On.mono oφ (Set.compl_subset_compl.2 Set.subset_union_left)) op
  have o₀ : On (R ∪ U ∪ s.M.sites)ᶜ s.C := by sites
  let s' : Y.Splitting S.ground v δ (univ.sup fun i => (b i).image (·.1.2.2)) :=
    { s with within := ⟨s.within.1.mono F.subset le_rfl, s.within.2.mono F.subset le_rfl⟩, const := ⟨trivial, trivial, trivial, trivial⟩ }
  refine (excess_le_rank_mul_excess_of_splitting s' y m d t far o₀ x oX oZ fun i => excess_edge_le s' y m d t far o₀ (by sites) (fit i)
    (fun _ mem => Finset.mem_sup.2 ⟨i, mem_univ i, mem_image_of_mem _ mem⟩) (near i)).trans ?_
  have k : rk s.C ≤ v * s.M'.unit / s.M.unit * rk s.C' := by rw [div_mul_eq_mul_div, le_div_iff₀ s.M.unit_pos]; linarith [s.rk_le]
  simp only [s', sum_add_distrib, ← sum_mul, sum_const, card_univ, nsmul_eq_mul]
  linarith [mul_lt_mul_of_pos_right small s.pos, mul_lt_mul_of_pos_right tiny s.pos,
    mul_le_mul_of_nonneg_right k (exc_nonneg (s.M.space ⊓ X) (rels Y s.M ⊔ (Z ⊔ hangs T s.M α)))]

end SteinbergForms.Minors.Modules.Rational
