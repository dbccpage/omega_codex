import Gln.GaussianModel.SteinbergForms.Frames.ScalarSections.CellKernels
import Gln.GaussianModel.SteinbergForms.Frames.ScalarSections.Transport
import Gln.GaussianModel.SteinbergForms.Lamination.Labels

noncomputable section

namespace SteinbergForms.Lam.Carry
open GaussianFoundations Maass RankTwoForms SteinbergRankThree.Half SteinbergRankThree.Lam SteinbergRankThree.Lam.Cuts Filter Topology MeasureTheory Function
open SteinbergRankThree (AdicField ℓ Bop)
open scoped NNReal Pointwise
open GaussianFoundations.Galois Lin.Sub Correction
open SteinbergRankThree.Surface.Var (steps)

theorem onto_of_cancel {Ω : Lin} [Tensor Ω] {f : Ω.Map Unit Unit} {N N' A B : Ω.Sub Unit} (l : f.image N ≤ N') (i : N ⊓ f.preimage B ≤ A)
    (e : exc N' B = exc N A) : N' ≤ f.image N ⊔ B := by
  have h : exc N A ≤ exc (f.image N) B := by rw [SteinbergRankThree.Including.excess_image_eq_excess_preimage₄, excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂]; linarith [rk_mono (le_inf inf_le_left i)]
  exact excess_eq_zero₂.1 (le_antisymm (by linarith [SteinbergRankThree.Correction.excess_sup_eq_sub_of_le l B]) (exc_nonneg ..))

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {W : Set Width} {t t' t₂ u v w : Width} {a k : ℕ}

theorem exists_steps {Y} (T : Ladder K Y W) {q : Terms σ Hs₂ LeafGroup} {x : ℕ → W} (h : ∀ i, i < k → HasWidth q (x (i + 1) - x i)) (u i) : ∀ a, i + a ≤ k →
    ∃ s, (T.pair (x i) u).Gives (T.pair (x (i + a)) u) (((q.pow a).eval 0).op _) s ∧ steps (fun i => Bop.val (T.map q (x i) (x (i + 1)))) i a = Bop.val s
  | 0, _ => ⟨1, .of_eq ((Terms.op_one _ _).trans (Label.mem_sections.1 (T.pair _ _).sec_mem).1), by simp [steps]⟩
  | a + 1, l => by
    obtain ⟨s, g, e⟩ := exists_steps T h u i a (by omega)
    refine ⟨T.map q (x (i + a)) (x (i + a + 1)) * s, ?_, by simp [steps, e]⟩
    rw [show ((q.pow (a + 1)).eval 0).op T.square.toCuts = (q.eval 0).op _ * ((q.pow a).eval 0).op _ from
      LinearMap.ext ((q.eval 0).op_mul ((q.pow a).eval 0) _)]
    exact g.comp (T.gives_eval (h _ l) u)

theorem unit {Y} (T : Ladder K Y W) (e w) : (T.frame e w).unit = cellUnit (T.label e).toCuts := Framing.frame_unit _

theorem width {Y} (T : Ladder K Y W) (e w) : (T.frame e w).width = rate • w.1 := Framing.frame_width _

omit [Datum] in
theorem smul_pair (c : ℝ) (e) : ![c • w, c • u] e = c • ![w, u] e := by fin_cases e <;> simp

theorem exists_carrier (p : Small) {S : Variety K 𝔾 Point} (lam : frames K ⊆ S.frames) (T : Ladder K p.Z W) (d : Layout a) (sites : T.sites = d.R)
    {x : Fin 2 → ℕ → W} (xe : ∀ e i, x e i = ![w, u] e + (i ⊓ k : ℕ) * u) (long : a < k) (c : Cutoff σ t₂ u p.pt p.W) (up : u.Pos)
    (gen : Spans σ K d.ι (a * u) v) (wide : v ≤ w) {V : Set 𝔾} (small : V ⊆ S.nhd) (cover : V ⊆ onLeaf 1 '' p.Z) {ψ : Cell 𝔾}
    (near : SetLike.coe ψ ⊆ p.U ×ˢ .Iic t₂) (graphs : ∀ {α β : Cell 𝔾}, α.Within V t → β.Within V t → InGraphs ψ α β)
    (thin : ∀ e, S.bound • t ≤ rate • ![w, u] e) (thick : S.bound • t' ≤ rate • w) :
    ∃ C : Carrier ⊤ S.frames .univ d k V t t' (rate • w) (rate • u), C.T = fun e i => T.frame e (x e i) := by
  obtain ⟨R, ι, _, _⟩ := d
  obtain rfl : T.sites = R := sites
  let d : Layout a := ⟨T.sites, ι, ‹_›, ‹_›⟩
  obtain ⟨q, qw, ql⟩ := p.exists_scalar (σ := σ) up
  obtain ⟨ξ, ξw, gen⟩ := gen
  have step {e i} (d : ℕ) (l : i + d ≤ k) : (x e (i + d)).1 = d * u + x e i := by rw [xe, xe, inf_eq_left.2 l, inf_eq_left.2 (by omega)]; push_cast; ring
  have le (e i) : ![w, u] e ≤ x e i := xe e i ▸ le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) up.le)
  have has (b : Option ι) {i} (l : i + d.deg b ≤ k) : HasWidth (b.elim q ξ) (x 0 (i + d.deg b) - x 0 i) := by
    rw [step _ l, add_sub_cancel_right]; cases b
    exacts [by simpa using qw, ξw _]
  have mon (b : Option ι) : HasWidth (b.elim (q.pow a) ξ) (a * u) := b.rec (qw.pow a) ξw
  have takes (b) {i} (l : i < k) : Takes (p.moved c (mon b)) (x 0 i) (x 1 0) (x 0 (i + 1)) (x 1 (a + 1)) := by
    rw [step 1 l, ← zero_add (a + 1), step (a + 1) (by omega)]
    refine ⟨by simp [up.le], le_add_of_nonneg_left (mul_nonneg (Nat.cast_nonneg _) up.le), ?_⟩
    convert p.moved_in c (mon b) using 2 <;> push_cast <;> ring
  have mem {e w} : T.frame e w ∈ S.frames := lam (Framing.frame_mem _)
  have rank {e t} {β : Cell 𝔾} (b : β.Within V t) (l : S.bound • t ≤ rate • ![w, u] e) (i y) :
      exc (T.frame e (x e i)).space ((T.frame e (x e i)).K y β) = cellUnit (T.label e).toCuts * β.area :=
    by rw [S.exc_K ⟨mem, b.1.trans small, (smul_le_smul_of_nonneg_left b.2 S.bound_pos.le).trans (l.trans
      ((smul_le_smul_of_nonneg_left (le e i) rate_pos.le).trans (width T e _).ge))⟩ y, unit]
  have apart {v w} : Disjoint (T.frame 0 v).sites (T.frame 1 w).sites := T.disjoint_sites.mono (T.subset _ _) (T.subset _ _)
  refine ⟨({
    T e i := T.frame e (x e i), pt := point p.pt, pt_mem := trivial, mem _ _ := mem, unit_eq _ _ := by simp only [unit], sites _ _ := T.subset _ _
    ξ b i := Bop.val (T.map (b.elim q ξ) (x 0 i) (x 0 (i + d.deg b)))
    Λ b i := Bop.val (T.form (p.moved c (mon b)) (x 0 i) (x 1 0) (x 0 (i + 1)) (x 1 (a + 1)))
    width_eq e i := by rw [width, xe, smul_add, mul_smul_comm, smul_pair]
    const_scalar _ _ := trivial, const_form _ _ := trivial, on_scalar _ _ := T.on_map _ _ _, on_form _ _ := T.on_form _ _ _ _ _
    scalar_K b _ _ l _ := T.map_K (has b l) _ _, form_K b _ _ l _ _ := T.form_K (takes b l) _ _ _
    comm_scalar := ?_, comm_form := ?_, comm_copy := ?_, spans := ?_, divides := ?_, scalar_onto := ?_, form_onto := ?_ } : Carrier ⊤ S.frames .univ d k V t t' (rate • w) (rate • u)), rfl⟩
  · intro b b' i l
    have h := has b (i := i + d.deg b') (by omega)
    rw [add_right_comm i (d.deg b')] at h ⊢
    rw [← map_mul, ← map_mul, T.map_comm (has b (by omega)) (has b' l) (has b' (by omega)) h]
  · intro b b' i l
    have h := has b (i := i + 1) (by omega)
    rw [add_right_comm i 1] at h ⊢
    rw [← map_mul, ← map_mul, T.form_map (has b l.le) (takes b' l) (takes b' (by omega)) h]
  · intro i g l e d
    have h (s : Bop K) : (perm g).onMap (Bop.val s) = Bop.val (g • s) := by simp
    rw [h, h, ← map_mul, ← map_mul, T.form_comm (p.onBoxes_moved _ _) (takes _ (Nat.lt_of_succ_lt l)) (takes _ l) e d]
  · intro i l
    exact (T.space_le_iSup (fun b => has (some b) l) ((step a l).symm ▸ gen (T.label 0) (x 0 i) (wide.trans (le 0 i)) :
      (T.label 0).sections (canonical (x 0 (i + a))) ≤ _)).trans (Finset.sup_univ_eq_iSup _).ge
  · intro y b i β α _ l r s
    obtain ⟨f, g, e⟩ := exists_steps T (q := q) (x := x 0) (fun _ => has none) (x 1 (a + 1)) (i + 1) a (show _ ≤ k by omega)
    rw [add_right_comm] at g
    have h := (((T.gives_eval (has b l.le) _).comp (T.gives_form (takes none l))).sub ((T.gives_form (takes b (by omega))).comp g)).image_space_le
      (p.moved_sub_mem c (mon none) (mon b) near (T.pair (x 0 i) (x 1 0)).sec_mem (Set.pi_mono fun a _ => T.window a))
    rw [map_sub, map_mul, map_mul, ← e, T.pair_space] at h
    exact h.trans (((T.framings _ _).sub_ker_graph one_ne_zero ψ).trans_le (inf_le_of_right_le ((Frame.D_le_box _ _ y (graphs s r)).trans
      (sup_le (inf_le_of_left_le le_sup_right) (inf_le_of_right_le le_sup_left)))))
  · intro i β l b
    exact onto_of_cancel (by simpa only [Frame.K_zero, Layout.deg] using T.map_K (has none l) (point p.pt) 0) (T.map_cancel p.vertex (has none l) ql (b.1.trans cover))
      ((rank (e := 0) b thick ..).trans (rank (e := 0) b thick ..).symm)
  · intro i β α l r s
    refine onto_of_cancel (by simpa only [Frame.K_zero] using T.form_K (takes none l) (point p.pt) 0 0)
      (T.form_cancel (ψ := ![β, α]) p.vertex (takes none l) (p.moved_leads _ _ (ql.pow a)) (Fin.forall_fin_two.2 ⟨r.1.trans cover, s.1.trans cover⟩)) ?_
    simp only [Matrix.cons_val, excess_inf_sup_of_on_compl₂ (Frame.on_space _) (Frame.on_K ..) (On.compl (Frame.on_space _) apart) (On.compl (Frame.on_K ..) apart),
      rank r (thin 0), rank s (thin 1)]

variable (K) in
theorem exists_lower [HasLabels K] (p : Small) : ∃ L : SteinbergRankThree.Lam.Label K Hs₂ Γ LeafGroup, L.window = p.Z ∧ L.Lower ∧
    L.unit = (Fintype.card (Var Hs₂)).factorial / volume.real p.Z := by
  let : MulAction Γ G := .compHom _ Γ.toG
  have : SMulInvariantMeasure Γ G volume := ⟨fun γ _ _ => measure_preimage_mul _ (Γ.toG γ) _⟩
  have e := G.measurePreserving_toGc.measure_preimage p.isOpen.nullMeasurableSet
  obtain ⟨L⟩ := HasLabels.out (K := K) Γ (G.measurePreserving_toGc.1 p.measurable) (e ▸ p.isOpen.measure_ne_zero _ ⟨1, p.one_mem⟩)
    (e ▸ measure_ne_top_of_subset subset_closure p.bounded.measure_ne_top)
  obtain ⟨L⟩ := (L.push G.measurePreserving_toGc (fun _ _ => map_mul ..) p.measurable).nonempty_labelling Hs₂
  exact ⟨.of L p.isOpen p.bounded ⟨1, p.one_mem⟩, rfl, Label.lower_of _ _ _ _, rfl⟩

theorem _root_.SteinbergForms.Lam.hasCarriers {I : Type} {σ : I → Scale} {K : I → Lin} [∀ i, Tensor (K i)] [∀ i, ValuedField (K i)] [∀ i, AdicField (σ i) (K i)]
    [∀ i, HasLabels (K i)] {S : ∀ i, Variety (K i) 𝔾 Point} {bound : ℝ} {nhd : Set 𝔾} (lam : ∀ i, frames (K i) ⊆ (S i).frames) (low : ∀ i, (S i).bound ≤ bound)
    (small : ∀ i, nhd ⊆ (S i).nhd) (mem : nhd ∈ 𝓝 1) : Variety.HasCarriers (fun i => (S i).frames) bound nhd := by
  obtain ⟨p⟩ := nonempty_small
  obtain ⟨C₀, gen⟩ := exists_spans
  have rp := rate_pos
  obtain ⟨C, ⟨one, big⟩, c₀, cost⟩ := (((eventually_ge_atTop 1).and (eventually_ge_atTop bound)).and
    ((eventually_ge_atTop C₀).and (eventually_ge_atTop (rate * p.cost * 2)))).exists
  obtain ⟨E, e, inside, compact⟩ := local_compact_nhds (interior_mem_nhds.2 p.nhds)
  obtain ⟨f, top, supp, le⟩ := exists_profile (G := 𝔾) compact isOpen_interior inside
  obtain ⟨V, v, div⟩ := exists_nhds_split_inv e
  refine ⟨C, big, nhd ∩ (V ∩ onLeaf 1 '' p.Z), inter_mem mem (inter_mem v (((isOpenEmbedding_onLeaf 1).isOpenMap _ p.isOpen).mem_nhds
    ⟨1, p.one_mem, by simp [onLeaf]⟩)), Set.inter_subset_left, fun {t t' w u a k} z long => ?_⟩
  obtain ⟨ι, _, gen⟩ := gen a
  obtain ⟨R, -, count, inf⟩ := (Set.infinite_univ (α := Site)).exists_subset_countable_infinite
  obtain ⟨g, apart⟩ := Site.exists_disjoint count count
  have sites : ∀ e, (![R, g '' R] e).Countable ∧ (![R, g '' R] e).Infinite := Fin.forall_fin_two.2 ⟨⟨count, inf⟩, count.image g, inf.image g.injective.injOn⟩
  let d : Layout a := ⟨_, ι, (sites · |>.1), by first | exact apart | exact apart.symm⟩
  have up := z.step_pos (by linarith); have uw := z.step_le one
  have between (e) (i : ℕ) : u ≤ ![w, u] e + (i ⊓ k : ℕ) * u ∧ ![w, u] e + (i ⊓ k : ℕ) * u ≤ w + k * u :=
    ⟨le_add_of_le_of_nonneg (by fin_cases e; exacts [uw, le_rfl]) (mul_nonneg (Nat.cast_nonneg _) up.le),
      add_le_add (by fin_cases e; exacts [le_rfl, uw]) (mul_le_mul_of_nonneg_right (Nat.mono_cast inf_le_right) up.le)⟩
  have vol : 0 < volume.real p.Z := ENNReal.toReal_pos (p.isOpen.measure_ne_zero _ ⟨1, p.one_mem⟩) (measure_ne_top_of_subset subset_closure p.bounded.measure_ne_top)
  obtain ⟨r, r0, unit, fit⟩ := ((eventually_le_nhds (a := 0) (b := (Fintype.card (Var Hs₂)).factorial / volume.real p.Z * haarRatio / m.factorial ^ 2)
    (by have := haarRatio_pos; positivity)).and (((continuous_mul_const (𝔾.vol (w + k * u))).tendsto' 0 0 (zero_mul _)).eventually_le_const one_pos)).exists_gt
  refine ⟨d, r * 𝔾.vol u, mul_pos r0 (𝔾.vol_pos up), fun j s large => ?_⟩
  have sp := Width.pos_one.mono large; have sv := 𝔾.vol_pos sp
  obtain ⟨L, window, lower, lu⟩ := exists_lower (K j) p
  let x (e) (i : ℕ) := rate⁻¹ • (s * (![w, u] e + (i ⊓ k : ℕ) * u))
  have size (e i) : r / 𝔾.vol s * 𝔾.vol (rate • x e i) = r * 𝔾.vol (![w, u] e + (i ⊓ k : ℕ) * u) := by rw [smul_inv_smul₀ rp.ne', 𝔾.vol_mul]; field_simp
  have ex := exists_ladder L lower (W := Set.range (uncurry x)) (((Set.finite_univ.prod (Set.finite_Iic k)).image (uncurry x)).subset
    (Set.range_subset_iff.2 fun i => ⟨(i.1, i.2 ⊓ k), by simp, by simp [uncurry, x]⟩)) (div_pos r0 sv)
    ((div_le_self r0.le (𝔾.vol_one ▸ 𝔾.vol_mono zero_le_one large)).trans (by rwa [cellUnit, lu])) (Set.forall_mem_range.2 fun (e, i) =>
      ⟨(sp.mul (up.mono (between e i).1)).smul (inv_pos.2 rp), (size e i).trans_le (le_trans (by gcongr r * ?_; exact 𝔾.vol_mono (up.le.trans (between e i).1) (between e i).2) fit)⟩)
    sites d.disjoint
  rw [window] at ex
  obtain ⟨T, eq, units⟩ := ex
  have scale {b c : ℝ} {t w : Width} (l : b ≤ c) (o : 0 ≤ t) (h : c • t ≤ w) : b • (s * t) ≤ s * w := sp.smul_mul_le.2 ((smul_le_smul_of_nonneg_right l o).trans h)
  obtain ⟨c⟩ := p.cutoff (σ j) (t := (2 : ℝ) • (s * t)) (u := rate⁻¹ • (s * u)) ((sp.mul z.pos).smul two_pos)
    ((le_inv_smul_iff_of_pos rp).2 (by rw [smul_smul, smul_smul]; exact scale cost z.pos.le z.thin))
  have thin := scale ((low j).trans big) z.pos.le z.thin
  have main := exists_carrier (t := s * t) (t' := s * t') (w := rate⁻¹ • (s * w)) (V := nhd ∩ (V ∩ onLeaf 1 '' p.Z)) (ψ := ((2 : ℝ) • (s * t)) • .cube f)
    (x := fun e i => ⟨x e i, (e, i), rfl⟩) p (lam j) T d eq (fun e i => by ext; fin_cases e <;> simp [x] <;> ring) long c ((sp.mul up).smul (inv_pos.2 rp))
    (gen _ _ _ ((sp.mul up).smul (inv_pos.2 rp))) (smul_comm rate⁻¹ C₀ (s * u) ▸ smul_le_smul_of_nonneg_left (scale c₀ up.le z.wide) (inv_pos.2 rp).le)
    (fun _ h => small j h.1) (fun _ h => h.2.2) ?near ?graphs ?thin ?thick
  case near =>
    rintro ⟨g, b⟩ h
    obtain ⟨o, l⟩ := (Cell.mem_scale_cube c.pos).1 h
    exact ⟨interior_subset (supp (right_ne_zero_of_mul ((o 0).trans (l 0)).ne')), fun i => (l i).le.trans (mul_le_of_le_one_right (c.pos i).le (le g))⟩
  case graphs =>
    intro α β h h' g g' b b' y y'
    refine (Cell.mem_scale_cube c.pos).2 ⟨(Cell.pos y).add (Cell.pos y').le, fun i => ?_⟩
    rw [← div_eq_mul_inv, top _ (div _ (h'.1 (Cell.mem_supp y')).2.1 _ (h.1 (Cell.mem_supp y)).2.1), mul_one, two_smul]
    exact add_lt_add ((Cell.lt_peak y i).trans_le (h.2 i)) ((Cell.lt_peak y' i).trans_le (h'.2 i))
  case thin => simpa [rp.ne'] using ⟨thin.trans (mul_le_mul_of_nonneg_left uw sp.le), thin⟩
  case thick =>
    rw [smul_inv_smul₀ rp.ne', sp.smul_mul_le]
    exact fun i => (le_total (t' i) 0).elim (fun o => (mul_nonpos_of_nonneg_of_nonpos (S j).bound_pos.le o).trans (up.mono uw i).le)
      fun o => (mul_le_mul_of_nonneg_right (low j) o).trans (z.thick i)
  rw [smul_inv_smul₀ rp.ne', smul_inv_smul₀ rp.ne'] at main
  refine main.imp fun C h e i => ?_
  rw [h, Frame.rk_space, Carry.unit, width, units, size]; exact mul_le_mul_of_nonneg_left (𝔾.vol_mono up.le (between e i).1) r0.le

end SteinbergForms.Lam.Carry
