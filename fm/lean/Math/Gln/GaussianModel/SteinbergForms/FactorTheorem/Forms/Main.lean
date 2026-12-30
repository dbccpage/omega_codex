import Gln.GaussianModel.SteinbergForms.FactorTheorem.Forms.FrameRelations
import Gln.GaussianModel.SteinbergForms.Model.FaithfulCoordinates

namespace SteinbergForms.Factor.Forms

open SteinbergRankThree.Half hiding slash canon gap spread decayingWeightFunction
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms SteinbergRankThree.Lam SteinbergForms.Lam Filter Topology
open SteinbergRankThree (AdicField)
open scoped NNReal

theorem exists_apart {X : Type*} {S : X → Set Site} {p : X → Prop} {A : Set Site} (a : A.Countable) (c : ∀ x, (S x).Countable)
    (h : ∀ B : Set Site, B.Countable → A ⊆ B → ∃ x, Disjoint B (S x) ∧ p x) :
    ∀ n, ∃ x : Fin n → X, (Pairwise fun a b => Disjoint (S (x a)) (S (x b))) ∧ ∀ a, Disjoint A (S (x a)) ∧ p (x a)
  | 0 => ⟨![], Subsingleton.pairwise, by simp⟩
  | n + 1 => by
    obtain ⟨x, d, k⟩ := exists_apart a c h n
    obtain ⟨y, e, q⟩ := h _ (a.union (Set.countable_iUnion fun i => c (x i))) le_sup_left
    rw [Set.disjoint_union_left, Set.disjoint_iUnion_left] at e
    exact ⟨Fin.cons y x, pairwise_fin_succ_iff.2 ⟨e.2, fun i => (e.2 i).symm, d⟩, Fin.cases ⟨e.1, q⟩ k⟩

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K]

theorem exists_margin {α : Cell 𝔾} {u₀ a} (h : (u₀, a) ∈ α) : ∃ V : Set Gd, IsOpen V ∧ u₀ ∈ V ∧ ∀ᶠ θ : ℝ in 𝓝[>] 0, ∀ U : Finset Gd, ∀ᶠ β in 𝔾.thin,
    ∀ t : Width, ∀ u ∈ U, ∀ v ∈ V, ∀ p ∈ t • β, ((v * u : Gd) * p.1, fun j => p.2 j + 2 * (θ • t) j) ∈ (t • α).about u := by
  have o : IsOpen {v : Gd | (v, a) ∈ α} := α.isOpen.preimage (by fun_prop)
  obtain ⟨V, c, near, sub⟩ := exists_compact_subset o h
  refine ⟨_, isOpen_interior, near, ?_⟩
  filter_upwards [eventually_all.2 fun j => Ioo_mem_nhdsGT (half_pos (Cell.pos h j))] with θ l U
  have a (u : Gd) : ∀ᶠ b : Gd in 𝓝 1, ∀ v ∈ V, (v * u * b * u⁻¹, a) ∈ α := c.eventually_forall_of_forall_eventually fun v m =>
    (o.preimage (f := fun p : Gd × Gd => p.2 * u * p.1 * u⁻¹) (by fun_prop)).eventually_mem (by simpa using sub m)
  refine (Cell.thin_forall (((eventually_all_finset U).2 fun u _ => a u).prod_nhds (eventually_all.2 fun j =>
    ((continuous_apply j).tendsto (0 : Width)).eventually_lt_const (sub_pos.2 (l j).2)))).mono fun β k t u i v m ⟨b, x⟩ n => ?_
  obtain ⟨pt, n⟩ := Cell.mem_scale.1 n
  have e (j) : ((fun j => x j + 2 * (θ • t) j) / t) j = (x / t) j + 2 * θ := by simp [add_div, mul_div_assoc, (pt j).ne']
  exact Cell.mem_about.2 (Cell.mem_scale.2 ⟨pt, α.lower' (subset_closure ((k _ n).1 u i v (interior_subset m)))
    (fun j => (e j).trans_gt (by linarith [Cell.pos n j, (l j).1])) fun j => (e j).trans_lt (by linarith [(k _ n).2 j, (l j).2])⟩)

theorem _root_.SteinbergForms.Lam.hasForms [HasLabels K] {X : Variety K 𝔾 Point} (e : X.frames = frames K) : X.ground.HasForms Gd.finite False := by
  obtain ⟨R, W₀, cW₀, lies⟩ := exists_lies
  obtain ⟨r, big, trials⟩ := exists_trials (Fin 2 × Fin 2) m R
  obtain ⟨r, big, rfl⟩ : ∃ s > 1, s * s = r := ⟨_, NNReal.sqrt_one ▸ NNReal.sqrt_lt_sqrt.2 big, NNReal.mul_self_sqrt r⟩
  obtain ⟨c, -, lies⟩ := lies r ‹_›
  have pr := Lam.rate_pos
  refine ⟨c, (1 / 2) ^ c, by positivity, (eventually_gt_atTop 0).frequently.mono fun w₀ pw => (Cell.thin_ne_zero.and
    (Cell.thin_support (G := 𝔾) (LeafGroup.isOpenEmbedding_groupInclusion.isOpen_range.mem_nhds ⟨1, map_one _⟩))).frequently.mono fun α ⟨ne, supp⟩ => ?_⟩
  obtain ⟨w, pos, ew⟩ : ∃ w > 0, Lam.rate * w = w₀ := ⟨_, div_pos pw pr, mul_div_cancel₀ _ pr.ne'⟩
  obtain ⟨u₀, a, mem⟩ := Cell.ne_zero.1 ne
  obtain ⟨g₀, eg⟩ := supp (Cell.mem_supp mem)
  obtain ⟨B, oB, near, margin⟩ := exists_margin mem
  obtain ⟨θ, margin, pθ, le⟩ := (margin.and (Ioc_mem_nhdsGT pos)).exists
  obtain ⟨M, thick⟩ := exists_lt_nsmul pθ w
  obtain ⟨N, oN, one, trials⟩ := trials M
  obtain ⟨Δ, V₀, cV₀, embeds, comm, good⟩ := exists_good ((continuous_const_mul u₀).tendsto' 1 _ (mul_one _) (oB.mem_nhds near)) (oN.mem_nhds one) cW₀
  refine ⟨V₀, cV₀, fun x i => Set.forall_mem_image.2 (G.toGc_surjective.forall.2 fun g k => (comm x i g k).symm), fun V nhd => ?_⟩
  obtain ⟨V', nhd', W, cW, lies⟩ := lies Δ V₀ cV₀ embeds V nhd
  obtain ⟨U, fin, good⟩ := good V' nhd'
  let O := W₀ ∩ ⋂ δ ∈ Δ, {g | shift (g 0) (g 1) δ ∉ interior V'}
  have cO : IsCompact O := cW₀.inter_right (isClosed_biInter fun δ _ => isOpen_interior.isClosed_compl.preimage (by fun_prop))
  replace good (g) (i : g ∈ O) : Good B N U g := fun g' h => (good g i.1 (Set.mem_iInter₂.1 i.2) (g' · * g₀) h).imp fun _ => .imp_left <| .imp fun _ =>
    .imp_right fun h k => by simpa [← eg, smul_G, mul_assoc] using h k
  refine ⟨U, fun u i => let ⟨g, a, b⟩ := fin u i; ⟨_, a, b⟩, fun n pn => ?_⟩
  obtain ⟨s, ps, es⟩ : ∃ s > 0, ∀ t : Width, wide (w • t) = (s : ℝ) • t := ⟨_, mul_pos (by simp [peakDeg]; positivity) pos, fun _ => smul_smul ..⟩
  obtain ⟨v, bv⟩ := exists_gt (c * (n * s))
  have pv : 0 < v := lt_of_le_of_lt (by positivity) bv
  refine ⟨fun _ => Lam.rate * (v + n * s), fun _ => by positivity,
    ((lies (n * s) (by positivity) v bv).and ((margin U).and Cell.thin_ne_zero)).frequently.mono fun β ⟨lies, margin, ne⟩ ε pε => ?_⟩
  obtain ⟨δ, pδ, small⟩ := exists_pos_mul_lt (mul_pos pε (pow_pos (Cell.area_pos.2 ne) 2)) (((Lam.rate * (v + n * s)) ^ (2 * 𝔾.m)) ^ 2)
  refine (lies δ pδ).imp fun ψ => .imp_right fun lies w' => ?_
  obtain ⟨v', bv', wider⟩ := ((eventually_gt_atTop v).and (eventually_all.2 fun j => eventually_ge_atTop (w' j / Lam.rate - n * s))).exists
  have pos' (k) : 0 < ![v, v'] k := by fin_cases k; exacts [pv, pv.trans bv']
  refine ⟨fun j i _ => j.1.elim (Lam.rate * (![v, v'] j.2 + i.1 * s)) fun _ => w₀, fun _ _ _ => rfl, le_rfl,
    fun j => (div_le_iff₀' pr).1 (sub_le_iff_le_add.1 (wider j)), fun t pt => ?_⟩
  let Y (i : Option (Fin (n + 1))) (k) : Width := i.elim (v + n * s) (![v, v'] k + ·.1 * s) • t
  have pY (i k) : (Y i k).Pos := pt.smul (by have := pos' k; cases i <;> dsimp only [Option.elim] <;> positivity)
  obtain ⟨L, _, window, T, F, pair, unit, sites⟩ := exists_pairs K pY cW Set.countable_empty
  have sub := Set.subset_iUnion (T · |>.sites)
  obtain ⟨Z, apart, onto⟩ := exists_apart (Set.countable_iUnion (T · |>.countable)) Copy.countable (fun A a l => exists_copy (L := L) (w := w • t) ‹1 < r› trials
    (pt.smul pθ) (fun j => mul_le_mul_of_nonneg_right le (pt j).le) (fun j => by simpa [mul_assoc] using mul_le_mul_of_nonneg_right thick.le (pt j).le)
    oB (margin t) cO good pn.ne' a ((Set.union_subset (T none).label_subset (T none).chart_subset).trans ((sub none).trans l))) c
  have far (a i) := ((onto a).1.mono_left (sub i)).symm
  let C : Chain L (w • t) (t • α) (t • β) U c n := ⟨Z, apart, (Y <| some ·), ⟨fun j => (pt.smul pos j).le, fun _ _ j => (pY _ _ j).le⟩,
    fun i => by ext; simp [Y, es]; ring, (T <| some ·), (F <| some ·), fun _ => (pair _).1, fun _ _ => unit _ _, fun _ _ => sites _ _, fun _ _ => far _ _⟩
  refine ⟨C.form, ⟨fun ⟨a, k⟩ i => e.ge ?_, fun _ _ => trivial, fun _ _ => trivial, trivial⟩, False.elim, C.valid, fun ⟨a, k⟩ i => ?_, C.le_rk,
    fun a i k x px => (frequently_point e Leaf.nonempty.some one_pos).mono (Set.forall_mem_image.2 fun z _ => (C.leak_point_eq_zero a i k z).trans_lt px), fun x lt never => ?_⟩
  · cases a; exacts [(pair _).1.mem k, (Z _).pair.mem k]
  · cases a; exacts [((pair _).1.width k).trans (by ext; simp [Y]; ring), ((Z _).pair.width k).trans (by ext; simp [← ew]; ring)]
  replace lies := lies v' bv' σ K t pt L window
  have en : (n * s) • t = n • wide (w • t) := by ext; simp [es, mul_assoc]
  rw [en] at lies
  obtain ⟨z, bad, lies⟩ := lies (C.row pn) (fun g i far y ry => row_onto _ _ _ _ fun a => (onto a).2 g ⟨i, Set.mem_iInter₂.2 fun δ k h => far δ k (interior_subset h)⟩ y ry)
    {z | ¬C.form.spill (t • β) (t • ψ) (point z) < x} fun y _ =>
      let ⟨_, ⟨z, a, b⟩, c⟩ := ((frequently_point e y (inv_pos.2 ell_pos)).and_eventually never).exists; ⟨z, by rwa [← b] at c, a⟩
  have a := C.spill_le pn (t • ψ) z
  have b := C.rdim_sections_inf_target_le_prod pn (pair none).1 (sites _ _) (far · _) (unit _ _)
  rw [show C.W 0 = ![v • t, v' • t] by ext k; fin_cases k <;> simp [C, Y],
    show C.W (.last n) = ![v • t + n • wide (w • t), v' • t + n • wide (w • t)] by rw [← en]; ext k; fin_cases k <;> simp [C, Y, add_mul]] at a
  conv_lhs at b => rw [show Y none = fun _ => v • t + n • wide (w • t) by rw [← en, ← add_smul]; rfl]
  have pu : 0 ≤ C.form.unit := C.unit_eq ▸ mul_nonneg (Finset.prod_nonneg fun k _ => (Frame.unit_pos _).le) (rk_nonneg _)
  refine bad (((a.trans lies).trans (mul_le_mul_of_nonneg_left b pδ.le)).trans_lt (lt_of_le_of_lt ?_ lt))
  simp only [Y, Option.elim, smul_smul, 𝔾.vol_smul, Fin.prod_const, Cell.area_scale pt]
  linear_combination 𝔾.vol t ^ 2 * C.form.unit * small.le

end SteinbergForms.Factor.Forms
