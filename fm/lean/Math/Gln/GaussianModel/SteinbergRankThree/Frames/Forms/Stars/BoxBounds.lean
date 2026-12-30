import Gln.GaussianModel.SteinbergRankThree.Lamination.FrameRank.UpperBound.StarBound
import Gln.GaussianModel.SteinbergRankThree.Lamination.Diagonals.TaylorIdentities

noncomputable section

namespace SteinbergRankThree.Lam.Upper

open GaussianFoundations Maass RankTwoForms Half Filter Topology Finset

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {ι : Type} [Fintype ι] [DecidableEq ι] {δ μ r : ℝ}

theorem starKer_le_boxKer (L : Label K (ι → Hs) (ι → Γ) (ι → G)) {o : ι} {F : List ι} (n : F.Nodup) (f : ∀ b, b ∈ F ↔ b ≠ o) {ψ φ : ι → Gt → ℝ}
    (i : ∀ b ≠ o, ∀ u v, 0 < φ o u → 0 < φ b v → φ o u + φ b v ≤ ψ b (v * u⁻¹)) (w x) : starKer L w o ψ ≤ L.boxKer (o :: F) (fun _ => x) φ := by
  refine fun s h => Cuts.mem_boxKer.2 fun Z y t c => ?_
  have all (b) : b ∈ o :: F := by simp [f, em]
  have m (b) := (c b (all b)).1
  choose u e l using fun b => (c b (all b)).2
  by_cases! p : ∃ b, t b ≤ 0
  · obtain ⟨b, p⟩ := p
    rw [List.prod_eq_zero (List.mem_map.2 ⟨b, all b, by simp [Cuts.pointJets, Cuts.along_of_nonpos p]⟩)]; rfl
  choose δ d z using fun b => (smul_point_eq_iff (u := (u o)⁻¹) (v := (u b)⁻¹) (y := y o) (z := y b)).1 (by simp [← e])
  let Q (b) := L.along b (fun _ => y b) (t b)
  have op (b) := isOper_taylorPoly (σ := σ) (.expo (t b)) (y b)
  have op' (b) := (op b).onFactor (P := fun _ => Hs) (a := b)
  have comm (a b) : Commute (Q a) (Q b) := by
    obtain rfl | n := eq_or_ne a b
    · rfl
    exact (L.app_comp (op' a) (op' b)).symm.trans ((L.app_congr ((op' a).comp (op' b)) ((op' b).comp (op' a))
      (((op a).onFactor_comm (P := fun _ => Hs) (op b) n).mono fun _ h => h ⊥)).trans (L.app_comp (op' b) (op' a)))
  have cut (Z b) : Commute (L.only Z) (Q b) := Cuts.commute_only_app Z (op' b)
  have Y (F : List ι) : MeasurableSet {g : ι → G | ∀ b ∈ F, g b ∈ Z b} :=
    measurableSet_setOfPred.2 (.forall fun b => .imp measurable_const ((m b).mem.comp (measurable_pi_apply b)))
  have A (a) (F : List ι) : ((a :: F).map fun a => L.pointJets a (Z a) (y a) (t a)).prod =
      L.only {g | ∀ b ∈ a :: F, g b ∈ Z b} * ((a :: F).map Q).prod := by
    induction F generalizing a with
    | nil => simp; rfl
    | cons b F h =>
      rw [List.map_cons, List.prod_cons, h, Cuts.pointJets, (cut _ a).symm.mul_mul_mul_comm, ← Cuts.only_inter (measurable_pi_apply a (m a)) (Y _)]
      simp only [List.forall_mem_cons (a := a)]; rfl
  have B (b) (k : b ∈ F) : ((o :: F).map Q).prod * L.along b (unitMat (δ b) • · o) (t o + t b) = ((o :: F).map Q).prod := by
    have := Cuts.box_mul_graph (L := L.toCuts) (γ := unitMat (δ b)) (y := y o) ((f b).1 k).symm (p o).le (p b).le le_rfl
      (add_pos (p o) (p b)).le (zero_add _).symm
    rw [Cuts.along_of_nonpos le_rfl, sub_zero, mul_one, mul_one, z] at this
    rw [((((List.perm_cons_erase k).cons o).trans (List.perm_append_comm (l₁ := [o, b]))).map Q).prod_eq'
      (List.pairwise_map.2 (List.pairwise_of_forall comm)), List.map_append, List.prod_append, mul_assoc]
    congr 1; simpa only [List.map, List.prod_cons, List.prod_nil, mul_one] using this.symm
  have C := List.prod_induction (l := F.map fun b => L.along b (unitMat (δ b) • · o) (t o + t b))
    (((o :: F).map Q).prod * · = ((o :: F).map Q).prod) (fun a b h k => by rw [← mul_assoc, h, k]) (mul_one _) (List.forall_mem_map.2 B)
  rw [A, ← C, (Commute.list_prod_right _ _ (List.forall_mem_map.2 fun b _ => cut _ b)).left_comm]
  refine LinearMap.ker_le_ker_comp _ _ (along_eq_zero h n f (δ := δ) (t := fun b => t o + t b) (Y _) fun g k b j => ?_)
  have q (b) := l b _ (k b (all b))
  refine (add_le_add (q o) (q b)).trans ((i b ((f b).1 j) _ _ ((p o).trans_le (q o)) ((p b).trans_le (q b))).trans_eq (congrArg _ ?_))
  simp [onLeaf, shift, d b, mul_assoc]

theorem excess_boxes_le (T : DisjointFramings K ι) (o : ι) {ψ φ : ι → Profile 𝔾} (i : ∀ b ≠ o, InGraphs (ψ b) (φ o) (φ b)) {p : ι → ℝ} (l : ∀ b ≠ o, ∀ u, ψ b u ≤ p b)
    (pδ : 0 < δ) (pμ : 0 < μ) (pr : 0 ≤ r) (span : ∀ t : ι → ℝ, (∀ b ≠ o, 0 < t b) → (∀ b ≠ o, t b ≤ p b + δ) → Spanning σ (fun b => (T b).w) o t μ r) :
    exc T.source.space (⨅ x, ⨆ b, (T b).frame.K x (φ b)) ≤ (∏ b, (T b).label.cellUnit) * (2 * r * vertexVolume) * ∏ b ∈ univ.erase o, (ψ b).area := by
  obtain ⟨F, n, f⟩ := exists_leaves o
  have := vertexVolume_pos
  refine ge_of_tendsto ((tendsto_finsetProd _ fun b _ => tendsto_above (ψ b)).const_mul _) ?_
  filter_upwards [Ioo_mem_nhdsGT pδ] with ε ⟨e, d⟩
  refine (excess_mono₃ T.source.sub_top.ge (le_iInf fun x => (T.source.sub_mono (starKer_le_boxKer _ n f (ψ := fun b => above ε (ψ b)) (φ := (φ ·))
    (fun b n u v p q => (i b n u v p q).trans (le_above e ..)) (fun b => (T b).w) x)).trans ?_)).trans ?_
  · rw [T.sub_boxKer (n.cons (by simp [f]))]; exact inf_le_right.trans (iSup₂_le_iSup ..)
  rw [T.source.excess_sub_eq_realModuleDim, inf_top_eq]
  refine ENNReal.toReal_le_of_le_ofReal (mul_nonneg (mul_nonneg (prod_nonneg fun b _ => (T b).label.cellUnit_pos.le) (by positivity))
    (by positivity))
    ((dim_star_of_spanning T.label (.pi fun b => keeps_metric (T b).w) (fun b => isSimple_above e (ψ b))
      (fun b n u => by linarith [above_lt_add e (ψ b) u, l b n u]) pμ pr span).trans_eq ?_)
  rw [show T.label.unit = ∏ b, (T b).label.unit from rfl]; congr 1
  simp only [Cuts.cellUnit, prod_mul_distrib, MeasureTheory.integral_div, prod_div_distrib, prod_const, ← card_univ, ← card_erase_add_one (mem_univ o)]
  ring

theorem excess_frames_le {T : Frame K 𝔾 Point} {L : ι → Frame K 𝔾 Point} (m : T ∈ frames K) (n : ∀ i, L i ∈ frames K) (root : ∀ i, Disjoint T.sites (L i).sites)
    (leaves : Pairwise fun i j => Disjoint (L i).sites (L j).sites) {α φ : ι → Profile 𝔾} {β} (k : ∀ i, InGraphs (α i) β (φ i))
    (pδ : 0 < δ) (pμ : 0 < μ) (pr : 0 ≤ r) (span : ∀ w t : Option ι → ℝ, (∀ b, 0 < w b) → ∑ b, w b = (T.width + ∑ i, (L i).width) / rate →
      (∀ b ≠ none, 0 < t b) → (∀ i, t (some i) ≤ (α i).peak + δ) → Spanning σ w none t μ r) :
    exc (T.space ⊓ univ.inf fun i => (L i).space) (⨅ x, T.K x β ⊔ univ.sup fun i => (L i).K x (φ i)) ≤
      T.unit * (2 * r * vertexVolume) * ∏ i, ((L i).unit * (α i).area) := by
  obtain ⟨F, g, rfl⟩ := m
  choose F' g' e using n
  obtain rfl := funext e
  have u : univ.erase (none : Option ι) = univ.map .some := by ext (_ | _) <;> simp
  let T : DisjointFramings K (Option ι) := ⟨(·.elim F F'), by
    rintro (_ | i) (_ | j) n; exacts [(n rfl).elim, root j, (root i).symm, leaves (by simpa using n)]⟩
  choose ψ _ a e using fun i => exists_untranslate F.frame (F' i).frame g (g' i) (α i)
  let moved {G : HaarGroup} (g : G) (ψ : Profile G) := g • ψ
  have := excess_boxes_le T none (ψ := (·.elim 0 ψ)) (φ := (·.elim (moved g β) fun i => moved (g' i) (φ i))) (p := (·.elim 0 fun i => (α i).peak))
    (Option.rec (absurd rfl) fun i _ u v p q => le_of_le_of_eq (k i (g⁻¹ * u) ((g' i)⁻¹ * v) p q) (by simp [e, mul_assoc]))
    (Option.rec (absurd rfl) fun i _ u => (e i u).trans_le ((α i).le_peak _)) pδ pμ pr fun t a l =>
      span _ t (fun b => (T b).pos) (by simp [T, Fintype.sum_option, ← mul_sum, ← mul_add, rate_pos.ne']) a fun i => l (some i) nofun
  refine (excess_mono₃ ?_ (iInf_mono fun x => iSup_le ?_)).trans (this.trans ?_)
  · rw [T.space_eq]; exact le_iInf (Option.rec inf_le_left fun i => inf_le_right.trans (inf_le (mem_univ i)))
  · rintro (_ | i); exacts [le_sup_left, le_sup_of_le_right (le_sup_of_le (mem_univ i) le_rfl)]
  simp only [u, Finset.prod_map, Fintype.prod_option, Function.Embedding.some_apply, Option.elim, T, a, Frame.translate_unit, Framing.frame_unit]
  rw [mul_right_comm F.label.cellUnit, mul_assoc (_ * _), ← prod_mul_distrib]

end SteinbergRankThree.Lam.Upper
