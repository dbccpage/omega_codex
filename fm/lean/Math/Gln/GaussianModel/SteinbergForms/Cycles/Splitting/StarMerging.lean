import Gln.GaussianModel.SteinbergForms.Cycles.Splitting.FormulaToSplitting
import Gln.GaussianModel.SteinbergForms.Cycles.Splitting.LeavesInForest

noncomputable section
namespace SteinbergForms.Cycle.Split
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Finset
open Minors.Modules (on_D)
seal Finset.inf Finset.sup

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : DimGroup} {P J : Type} [MulAction G P] [Fintype J] [Nonempty J] {η : ℝ} {R : Set Site}
  {S : Variety Ω G P} [S.Smooth] {F : S.Ground} {N : Frame Ω G P} {B T : Tuple Ω G P (Fin 2)} {ψ : Fin 2 → Cell G}
set_option linter.unusedSectionVars false

theorem inf_two {α : Type} [SemilatticeInf α] [OrderTop α] (f : Fin 2 → α) : univ.inf f = f 0 ⊓ f 1 := by simp [Fin.univ_succ]
theorem sup_two {α : Type} [SemilatticeSup α] [OrderBot α] (f : Fin 2 → α) : univ.sup f = f 0 ⊔ f 1 := by simp [Fin.univ_succ]

variable (S B) in
theorem thin_boxes : ∀ᶠ δ in G.thin, ∀ ε > 0, ∃ s : Finset (P × {c : Fin 2 → Cell G // InGraphs δ (c 0) (c 1) ∧ ∀ k, (c k).supp ⊆ S.nhd ∧ (c k).peak ≤ δ.peak}),
    exc (B.space ⊓ s.inf fun b => univ.sup fun k => (B.frame k).K b.1 (b.2.1 k)) ((B.frame 0).D (B.frame 1) δ) ≤ ε := by
  obtain ⟨W, n, div⟩ := exists_nhds_split_inv S.nhd_mem
  filter_upwards [Cell.thin_support S.nhd_mem, Cell.thin_support (inv_mem_nhds_one G n)] with δ small supp ε pos
  refine ((Continuous.tendsto' (f := fun X => exc (B.space ⊓ X) ((B.frame 0).D (B.frame 1) δ)) (by fun_prop) _ _ (excess_eq_zero₂.2 ?_)).comp
    (tendsto_finsetInf _)).eventually (ge_mem_nhds pos) |>.exists
  rw [Tuple.space, inf_two]
  refine Frame.le_D.2 ⟨inf_le_left, fun x A C i => ?_⟩
  obtain rfl | ⟨u, a, m⟩ := (eq_or_ne A 0).imp_right Cell.ne_zero.1; · exact inf_le_left.trans (Frame.box_zero_left ..).ge
  obtain rfl | ⟨w, c, k⟩ := (eq_or_ne C 0).imp_right Cell.ne_zero.1; · exact inf_le_left.trans (Frame.box_zero_right ..).ge
  have closed {ψ} := Cell.supp_subset_iff (ψ := ψ) S.compact_nhd.isClosed
  refine le_trans (inf_le_inf_left _ (iInf_le _ (u • x, ⟨![A.about u⁻¹, C.about u⁻¹], i.about _, Fin.forall_fin_two.2 ⟨⟨closed.2 fun g e l => ?_, ?_⟩, closed.2 fun g e l => ?_, ?_⟩⟩))) ?_
  rotate_left
  · simpa [div_eq_mul_inv, mul_assoc] using div _ (supp (Cell.mem_supp (i (g * u) _ e _ (by simpa using l) k))) _ (supp (Cell.mem_supp (i _ _ _ _ m k)))
  · simpa using Cell.peak_le δ.peak_nonneg fun _ _ l => (le_add_of_nonneg_right (Cell.pos k).le).trans (Cell.le_peak (i _ _ _ _ l k))
  · simpa using small (Cell.mem_supp (i _ (g * u) _ e m (by simpa using l)))
  · simpa using Cell.peak_le δ.peak_nonneg fun _ _ l => (le_add_of_nonneg_left (Cell.pos m).le).trans (Cell.le_peak (i _ _ _ _ m l))
  have d := B.disjoint zero_ne_one
  simpa [sup_two, Frame.K_smul, Cell.about_about, Frame.box] using (inf_sup_le' (Frame.on_space _) (Frame.on_K _ x A) (On.compl (Frame.on_space _) d)
    (On.compl (Frame.on_K _ x C) d)).trans (sup_le_sup (inf_le_inf_right _ inf_le_right) (inf_le_inf_right _ inf_le_left))

variable (mb : ∀ k, B.frame k ∈ F.frames) (r : R.Countable) (sub : T.sites ⊆ R) (off : Disjoint R B.sites)
include mb r sub off

set_option maxHeartbeats 400000 in
theorem thin_stars : ∀ᶠ δ in G.thin, ∀ η > 0, ∀ A : Tuple Ω G P (Option J × Fin 2), (∀ x, A.frame x ∈ F.frames) → Disjoint (R ∪ B.sites) A.sites →
    (∀ k, (B.frame k).width = ∑ j, (A.frame (j, k)).width ∧ S.bound • (ψ k).peak ⊔ S.bound • δ.peak ≤ (A.frame (none, k)).width) →
      ∀ᶠ α in thins G J (Fin 2), ∀ U : Set Site, U.Countable → Disjoint U (R ∪ B.sites ∪ A.sites) → ∃ (c : Ω.Sub Unit) (f : Ω.Map Unit Unit),
        zone F.const (U ∪ R ∪ B.sites)ᶜ c ∧ (zone F.const (U ∪ R)ᶜ).HasMap f ∧
        rk c * B.unit = ∏ k, (A.frame (none, k)).unit * ∏ j, (A.frame (some j, k)).unit * (α j k).area ∧ c ⊓ B.space ≤ f.image A.space ∧
        exc (f.image ((A.frame (none, 0)).D (A.frame (none, 1)) δ ⊔ univ.sup fun k => univ.sup fun j => (A.frame (none, k)).D (A.frame (some j, k)) (α j k)))
          ((B.frame 0).D (B.frame 1) δ) ≤ η * rk c ∧
        ∀ k, exc (f.image ((A.frame (none, k)).D (T.frame k) (ψ k))) ((B.frame k).D (T.frame k) (ψ k)) ≤ η * rk c := by
  classical
  filter_upwards [thin_boxes S B] with δ boxes η pos A ma dis h
  obtain ⟨s, cuts⟩ := boxes _ (half_pos pos)
  obtain ⟨ε, pε, small⟩ := exists_pos_mul_lt (half_pos pos) (2 * #s + 2)
  have eq (k) : Option.elim' (A.frame (none, k)) (fun j => A.frame (some j, k)) = fun j => A.frame (j, k) := by ext1 (_ | _) <;> rfl
  have join (k) := thin_joins (T := A.frame (none, k)) (L := fun j => A.frame (some j, k)) (eq k ▸ ⟨fun _ => F.subset (ma _), fun _ _ n => A.disjoint (by simpa)⟩)
    (eq k ▸ fun _ => ma _) (mb k) (by simp [h]) r A.countable (eq k ▸ fun _ => A.subset_sites _) (by sites [B.subset_sites k]) (s.image (·.2.1 k))
    (fun _ : Unit => T.frame k) (fun _ => none) (fun _ => ψ k) (fun _ => ⟨(T.subset_sites k).trans sub, le_sup_left.trans (h k).2⟩) (mul_pos pε (B.frame k).rk_pos)
  have jets (k) : Tendsto (fun α => (A.frame (none, k)).unit * (∏ j, (A.frame (some j, k)).unit * (α j k).area) / (B.frame k).unit) (thins G J (Fin 2)) (𝓝 0) := by
    simpa using ((tendsto_finsetProd univ fun j _ => (Cell.tendsto_area_thin.comp (tendsto_thins j k)).const_mul (A.frame (some j, k)).unit).const_mul
      (A.frame (none, k)).unit).div_const (B.frame k).unit
  filter_upwards [eventually_all.2 fun k => (tendsto_pi.2 (tendsto_thins · k)).eventually (join k), eventually_all.2 fun k => (jets k).eventually_le_const one_pos,
    eventually_all.2 fun k => eventually_all.2 fun j => (tendsto_thins j k).eventually Cell.thin_ne_zero] with α join le ne U u far
  have p (k) := div_pos (mul_pos (A.frame (none, k)).unit_pos (Stars.jets_pos (fun j => A.frame (some j, k)) (ne k))) (B.frame k).unit_pos
  obtain ⟨Q, apart, H⟩ := Scalar.exists_pairwise_disjoint (p := fun k Q => Q.Countable ∧ Disjoint (U ∪ (R ∪ B.sites ∪ A.sites)) Q ∧
      ∃ c : Ω.Sub Unit, zone F.const Q c ∧ rk c = _) fun k V v =>
    have ⟨c, z, e⟩ := exists_rk_zone F.rich (not_countable_compl (v.union (u.union ((r.union B.countable).union A.countable)))) (p k).le (le k)
    have ⟨Q, l, q, o⟩ := On.exists_countable z.2
    have d := Set.disjoint_union_left.1 (Set.subset_compl_iff_disjoint_left.1 l); ⟨Q, q, d.1, q, d.2, c, ⟨z.1, o⟩, e⟩
  choose cq fresh c zc rc using H
  choose θ j diag using fun k => join k ⊤ (c k) (Class.top _) (zone_mono (by sites [fresh k, B.subset_sites k]) (zc k)) (rc k ▸ p k)
    (by simp [rc, (B.frame k).unit_pos.ne'])
  let V (k) := ⋃ j, (A.frame (j, k)).sites
  have sv (k) : V k ⊆ A.sites := Set.iUnion_subset fun _ => A.subset_sites _
  let Z (k) := V k ∪ ((B.frame k).sites ∪ ((T.frame k).sites ∪ Q k))
  have za (j k) : (A.frame (j, k)).sites ⊆ Z k := fun _ m => .inl (Set.mem_iUnion.2 ⟨j, m⟩)
  have zb (k) : (B.frame k).sites ⊆ Z k := fun _ m => .inr (.inl m)
  have zt (k) : (T.frame k).sites ⊆ Z k := fun _ m => .inr (.inr (.inl m))
  obtain ⟨f, zf, range, one, all⟩ := exists_product_off (Z := Z) (θ := θ) (k := F.const) (fun a b n => by
    have : Disjoint (V a) (V b) := by simpa [V] using fun _ _ => A.disjoint (by simp [n])
    have := apart n; clear apart; unfold Z
    sites [sv a, sv b, fresh a, fresh b, B.subset_sites a, B.subset_sites b, T.subset_sites a, T.subset_sites b, B.disjoint n, T.disjoint n])
    (fun k => (A.countable.mono (sv k)).union ((Frame.countable _).union ((Frame.countable _).union (cq k)))) (u.union r)
    (fun k => (j k).mem.mono (zone_mono (by unfold Z; sites [sv k, fresh k, B.subset_sites k, T.subset_sites k])))
    (fun k => Class.inf _ (On.inr (On.inr (On.inr (zc k).2))) (On.mono (Frame.on_space _) (zb k))) (j · |>.range)
  rw [show (univ.inf fun k => c k ⊓ (B.frame k).space) = univ.inf c ⊓ B.space from inf_inf] at range one all
  have z : zone F.const (U ∪ R ∪ B.sites)ᶜ (univ.inf c) := Class.finsetInf _ fun k _ => zone_mono (by sites [fresh k]) (zc k)
  replace one {k X Y} (x : On (Z k) X) (y : On (Z k) Y) (l : exc ((θ k).image X) Y ≤ ε * rk (B.frame k).space * rk (c k)) :=
    (one (η := ε) x y (by rwa [inf_comm, Indep.rk_inf (by sites [(zc k).2, fresh k, B.subset_sites k, (B.frame k).on_space]), ← mul_assoc])).trans
      (mul_le_mul_of_nonneg_left (rk_mono inf_le_left) pε.le)
  have bound := mul_le_mul_of_nonneg_right small.le (rk_nonneg (univ.inf c))
  refine ⟨_, f, z, zf, by simp only [rk_finset apart (zc · |>.2), Tuple.unit, ← prod_mul_distrib, rc, div_mul_cancel₀ _ (Frame.unit_pos _).ne', Stars.jets], ?_, ?_,
    fun k => (one (on_D (za ..) (zt k)) (on_D (zb k) (zt k)) (diag k ())).trans (mul_le_mul_of_nonneg_right (by nlinarith [(#s).cast_nonneg (α := ℝ)]) (by simp))⟩
  · have := all (η := 0) (X := fun k => univ.inf fun j => (A.frame (j, k)).space) (fun k => Class.finsetInf _ fun j _ => On.mono (Frame.on_space _) (za j k))
      fun k => (excess_eq_zero₂.2 ((j k).onto.trans (Lin.Map.image_mono _ fun v => by simp [Stars.spaces, Option.forall]))).trans_le (zero_mul _).ge
    exact (excess_eq_zero₂.1 (le_antisymm (by simpa using this) (exc_nonneg ..))).trans (f.image_mono fun v => by simp +contextual [-Fin.forall_fin_two, Tuple.space])
  have cut := mul_le_mul_of_nonneg_right cuts (rk_nonneg (univ.inf c))
  rw [← excess_inf_eq_mul_rank (Class.inf _ B.on_space (Class.finsetInf _ fun _ _ => Class.finsetSup _ fun k _ => On.mono (Frame.on_K ..) (B.subset_sites k)))
    (on_D (B.subset_sites 0) (B.subset_sites 1)) (On.mono z.2 (by simp))] at cut
  have box (b) (m : b ∈ s) := quotRank_image_sup_le fun k => one (On.mono (Frame.on_K ..) (za none k)) (On.mono (Frame.on_K ..) (zb k))
    ((j k).kernels none b.1 _ (mem_image_of_mem _ m) ⟨F.subset (ma _), (b.2.2.2 k).1,
      (smul_le_smul_of_nonneg_left (b.2.2.2 k).2 S.bound_pos.le).trans (le_sup_right.trans (h k).2)⟩)
  have edge := ((Nearly.sum s fun b m => nearly_image (box b m)).and ((nearly cut).comp f)).excess_image_le_of_nearly (X := (A.frame (none, 0)).D (A.frame (none, 1)) δ)
    fun y l p => p.2 ⟨⟨(apply_mem_of_range range y).2, mem_finsetInf.2 fun b m => p.1 b m
      (mem_of l ((Frame.D_le_box _ _ _ b.2.2.1).trans ((sup_le_sup inf_le_left inf_le_right).trans (sup_two fun k => (A.frame (none, k)).K b.1 (b.2.1 k)).ge)))⟩,
        (apply_mem_of_range range y).1⟩
  have ties := quotRank_image_sup_le fun k => one (Class.finsetSup (s := univ) _ fun j _ => on_D (ψ := α j k) (za none k) (za (some j) k)) (Class.bot _)
    ((excess_le_rk₂ ..).trans (j k).ties)
  rw [sup_bot, excess_bot₂] at ties
  grw [f.image_sup, excess_sup_le₂, edge, excess_le_rk₂, ties]
  simp only [Finset.sum_const, nsmul_eq_mul, Fintype.card_fin, Nat.cast_ofNat]; linarith

theorem thin_double (n : N ∈ F.frames) (far : Disjoint R N.sites) (w : N.width = (B.frame 0).width + (B.frame 1).width)
    (fit : ∀ k, S.bound • (ψ k).peak ≤ (B.frame k).width) (pos : 0 < η) :
    ∀ᶠ δ in G.thin, ∀ A : Tuple Ω G P (Option J × Fin 2), (∀ x, A.frame x ∈ F.frames) → Disjoint (R ∪ B.sites) A.sites →
      (∀ k, (B.frame k).width = ∑ j, (A.frame (j, k)).width ∧ S.bound • (ψ k).peak ⊔ S.bound • δ.peak ≤ (A.frame (none, k)).width) →
        ∀ᶠ α in thins G J (Fin 2), ∀ a c, zone F.const (R ∪ B.sites ∪ A.sites)ᶜ a → zone F.const (R ∪ N.sites)ᶜ c → 0 < rk c →
          rk c * N.unit = rk a * δ.area * ∏ k, (A.frame (none, k)).unit * ∏ j, (A.frame (some j, k)).unit * (α j k).area →
            ∃ f : Ω.Map Unit Unit, (zone F.const Rᶜ).HasMap f ∧ f.range ≤ c ⊓ N.space ∧ c ⊓ N.space ≤ f.image (A.space ⊓ a) ∧
              rk (f.image ((A.frame (none, 0)).D (A.frame (none, 1)) δ ⊔
                univ.sup fun k => univ.sup fun j => (A.frame (none, k)).D (A.frame (some j, k)) (α j k))) ≤ η * rk c ∧
              ∀ k, exc (f.image ((A.frame (none, k)).D (T.frame k) (ψ k))) (N.D (T.frame k) (ψ k)) ≤ η * rk c := by
  have eq (k) : Option.elim' (B.frame 0) (fun _ => B.frame 1) (![none, some ()] k) = B.frame k := by fin_cases k <;> rfl
  have join := thin_joins (T := B.frame 0) (L := fun _ : Unit => B.frame 1) ((Frames.IsFamily.single (F.subset (mb 1))).cons (F.subset (mb 0)) fun _ => B.disjoint zero_ne_one)
    (Option.forall.2 ⟨mb 0, fun _ => mb 1⟩) n (by simpa) r B.countable (Option.forall.2 ⟨B.subset_sites 0, fun _ => B.subset_sites 1⟩) (off.union_right far) ∅
    T.frame ![none, some ()] ψ (fun k => ⟨(T.subset_sites k).trans sub, (eq k).symm ▸ fit k⟩) (half_pos pos)
  filter_upwards [(tendsto_pi.2 fun _ : Unit => tendsto_id).eventually join, Cell.thin_ne_zero, thin_stars (J := J) (ψ := ψ) mb r sub off] with δ join ne stars A ma dis h
  have := Cell.area_pos.2 ne; have := B.unit_pos; have := N.unit_pos
  filter_upwards [stars (η / 2 * (B.unit * δ.area / N.unit)) (by positivity) A ma dis h] with α stars a c za zc pc rank
  obtain ⟨U, l, u, oa⟩ := On.exists_countable za.2
  obtain ⟨b, f, zb, zf, rb, onto, ties, diag⟩ := stars U u (Set.subset_compl_iff_disjoint_right.1 l)
  have ob : On _ _ := zb.2; have of : On _ _ := zf.2
  rw [← rb] at rank
  obtain ⟨V, v, big, vb, vf⟩ := Site.exists_large ((Site.eventually_subset ((r.union B.countable).union A.countable)).and ((eventually_on b).and (eventually_on f.graph)))
  have inside : R ⊆ V \ U ∧ B.sites ⊆ V \ U ∧ A.sites ⊆ V \ U := ⟨by sites, by sites, by sites⟩
  obtain ⟨g, zg, -, times⟩ := exists_times (c := a) (φ := f) F.rich (v.mono Set.sdiff_subset) inside.1 ⟨zf.1, by sites⟩ (by sites) ⟨za.1, by sites⟩
  obtain ⟨θ, j, last⟩ := join (b ⊓ a) c ⟨Class.inf _ zb.1 za.1, by sites⟩ zc pc
    (by rw [rank, Indep.rk_inf (by sites)]; simp [Stars.jets, Tuple.unit]; ring)
  have sa (x) := (A.subset_sites x).trans inside.2.2; have sb (k) := (B.subset_sites k).trans inside.2.1
  have key {X Y Z} (x : On (V \ U) X) (y : On (V \ U) Y) (p : exc (f.image X) Y ≤ η / 2 * (B.unit * δ.area / N.unit) * rk b)
      (q : exc (θ.image Y) Z ≤ η / 2 * rk c) : exc ((θ.comp g).image X) Z ≤ η * rk c := by
    have := rk_nonneg a
    grw [Lin.Map.image_comp, excess_triangle₄ _ (θ.image Y), θ.excess_image_le₄, (times x y).1, p, q, eq_div_of_mul_eq N.unit_pos.ne' rank]
    exact le_of_eq (by ring)
  refine ⟨θ.comp g, j.mem.comp zg, by simpa using (θ.image_mono le_top).trans j.range, ?_, ?_, fun k => ?_⟩
  · have := (times (X := A.space) (Y := b ⊓ B.space) (On.mono A.on_space inside.2.2) (by sites [B.on_space])).2
    rw [excess_eq_zero₂.2 onto, zero_mul] at this
    rw [Lin.Map.image_comp]
    exact j.onto.trans (θ.image_mono (le_trans (fun v => by simp +contextual [Stars.spaces, Tuple.space, Fin.forall_fin_two]) (excess_eq_zero₂.1 (this.antisymm (exc_nonneg ..)))))
  · rw [← excess_bot₂]
    exact key (Class.sup _ (on_D (sa _) (sa _)) (Class.finsetSup _ fun _ _ => Class.finsetSup _ fun _ _ => on_D (sa _) (sa _))) (on_D (sb _) (sb _)) ties
      (by simpa [Stars.starRelations] using j.ties)
  have t := ((T.subset_sites k).trans sub).trans inside.1
  exact key (on_D (sa _) t) (on_D (sb _) t) (diag k) (eq k ▸ last k)

end SteinbergForms.Cycle.Split
