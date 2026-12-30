import Gln.GaussianModel.MaassForms.Curve.ChineseRemainder.Basic
import Gln.GaussianModel.MaassForms.Curve.Slopes
import Gln.GaussianModel.Foundations.Fibres.SortedChains

noncomputable section

namespace Maass.Curve.Remainder

open GaussianFoundations GaussianFoundations.Galois Lin.Sub Filter Topology Finset

theorem sum_ht_sorted_eq_mul {L : Lin} [World L] {B : ℕ → L.Sub Unit} {e : ℝ} (b : ∀ i, Bdl (B i)) (I : Pairwise fun i j => Indep (B i) (B j))
    (he : ∀ i, ht (B i) = e) (j : ℕ) : ∑ r ∈ range j, ht (sorted B j (r + 1)) = j * e := by
  induction j with
  | zero => simp
  | succ j ih =>
    have step r : ht (sorted B (j + 1) (r + 1)) =
        (1 - rk (B j)) * ht (sorted B j (r + 1)) + rk (B j) * ht (sorted B j r) + (rk (sorted B j r) - rk (sorted B j (r + 1))) * e := by
      simp only [sorted_eq_atLeast (I.set_pairwise _)]
      rw [range_add_one, ht_atLeast_insert (fun i _ => b i) notMem_range_self (b j) fun i h => I (mem_range.1 h).ne, he]
    simp only [step, sum_add_distrib, ← mul_sum, ← sum_mul]
    rw [sum_range_sub' fun r => rk (sorted B j r), sum_range_succ, sum_range_succ' fun r => ht (sorted B j r), ih, sorted_eq_bot B j.lt_succ_self]
    simp; ring

variable {Ω Ω' : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] [Tensor Ω'] {G : HaarGroup} {P : Type} [MulAction G P] [Points G P] {ι : Type} [Finite ι]
  {C : Curve Ω G P} {v : C.Var} {T : Frame Ω G P} {ε : ℝ}

theorem ht_sorted {B : ℕ → Ω.Sub Unit} {p e : ℝ} (b : ∀ i, v.Subbundle₃ (B i)) (I : Pairwise fun i j => Indep (B i) (B j)) (hp : ∀ i, rk (B i) = p)
    (he : ∀ i, v.ht (B i) = e) :
    (∀ j, ∑ r ∈ range j, v.ht (sorted B j (r + 1)) = j * e) ∧ ∀ m r, v.ht (sorted B (m + 1) r) ≤ (m + 1) * (1 - binTail p m r) * e := by
  obtain ⟨L, _, _, Q, _, _, ⟨s⟩⟩ := v.exists_small
  choose A a using fun i => SitedFieldEmbedding.range_apply _ |>.1 (s.range_eq ▸ v.mem_field_of_bdl (b i))
  obtain rfl := funext a
  replace I : Pairwise fun i j => Indep (A i) (A j) := I.mono fun _ _ => .imp fun _ => by simp
  simp only [s.bdl_iff, s.ht_eq, Emb.rk_eq, ← Hom.map_sorted] at b hp he ⊢
  exact ⟨sum_ht_sorted_eq_mul b I he, Fibres.ht_sorted_le b I hp he⟩

theorem sorted_Γ_le (m : T ∈ v.frames) {B : ℕ → Ω.Sub ι} (b : ∀ i, v.dom T (B i)) {j r} (l : r < j) :
    sorted (fun i => v.Γ T (B i)) j (r + 1) ≤ v.Γ T (sorted B j (r + 1)) :=
  (sorted_rel' (fun S A => v.dom T A ∧ S ≤ v.Γ T A)
    (fun h h' => ⟨Class.sup _ h.1 h'.1, sup_le (h.2.trans (v.Γ_mono T le_sup_left)) (h'.2.trans (v.Γ_mono T le_sup_right))⟩)
    (fun h h' => ⟨Class.inf _ h.1 h'.1, v.Γ_inf m h.1 h'.1 ▸ inf_le_inf h.2 h'.2⟩) (fun i _ => ⟨b i, le_rfl⟩) r.succ_pos l).2

theorem wide_sorted {B : ℕ → Ω.Sub Unit} {p e : ℝ} (b : ∀ i, v.Subbundle₃ (B i)) (I : Pairwise fun i j => Indep (B i) (B j)) (hp : ∀ i, rk (B i) = p)
    (he : ∀ i, v.ht (B i) = e) {j r} (l : r ≤ j) (hε : 0 < ε) :
    ∀ᶠ T in wide v, exc (v.Γ T (sorted B j r)) (sorted (fun i => v.Γ T (B i)) j r) ≤ ε * T.unit := by
  obtain _ | r := r
  · exact .of_forall fun T => (excess_eq_zero₂.2 (by simp)).trans_le (mul_pos hε T.unit_pos).le
  obtain ⟨R, c, o⟩ := exists_on_family B
  have t := tendsto_finsetSum (range j) fun k _ => v.tendsto_h1 (Class.sorted _ (j := j) (k := k + 1) fun i _ => b i)
  obtain ⟨W, h⟩ := eventually_atTop.1 (t.eventually_le_const (u := ε) (by simpa))
  filter_upwards [wide_mem v, wide_width v W, wide_disjoint v c] with T m w d
  have a i : v.dom T (B i) := v.dom_iff.2 ⟨v.mem_field_of_bdl (b i), On.compl (o i) d⟩
  refine (single_le_sum (f := fun r => exc (v.Γ T (sorted B j (r + 1))) (sorted (fun i => v.Γ T (B i)) j (r + 1))) (by simp) (mem_range.2 l)).trans ?_
  rw [sum_congr rfl fun k h => excess_of_ge₂ (sorted_Γ_le m a (mem_range.1 h)), sum_sub_distrib, sum_rk_sorted]
  simp only [v.rk_Γ m (a _), v.rk_Γ m (Class.sorted _ fun i _ => a i), ← mul_sum, ← mul_sub, mul_comm ε]
  refine mul_le_mul_of_nonneg_left ?_ T.unit_pos.le
  have s := sum_le_sum (s := range j) fun i _ => v.le_ht (b i) T.width
  replace h := h _ w
  simp only [Var.h1, sum_sub_distrib, sum_add_distrib, ← mul_sum, sum_rk_sorted, (ht_sorted b I hp he).1, he, sum_const, card_range, nsmul_eq_mul] at h s
  linarith

variable (σ : PartialFieldEmb v.const Ω') {L : Ω'.Sub Unit} {B : Ω.Sub ι}

theorem rk_Γ_inf_le (m : T ∈ v.frames) (b : v.field B) (o : On T.sitesᶜ B) (l : L ≤ σ (T.K 0)) (n : On T.sites L) :
    rk (σ (v.Γ T B) ⊓ L.pow ι) ≤ rk B * rk L := by
  refine le_of_forall_pos_le_add fun ε p => ?_
  have u := T.unit_pos
  obtain ⟨α, h, a, s⟩ := ((thin_cell b (ε := ε / ((|T.width| + 1) * T.unit)) (by positivity)).and
    (thin_mass_pos.and (tendsto_mass_thin.eventually_le_const one_pos))).exists
  have lo := (div_le_iff₀ a).1 (Nat.le_ceil (|T.width| / α.mass))
  refine (rk_inf_le m n l ((le_abs_self _).trans lo) ((remote_rational v).frequently.mono fun x r => ⟨_, on_const σ (v.const_val r b) ((v.val x).on b o),
    ((σ.rk_eq (v.const_val r b)).trans ((v.val x).rk_eq b)).le, (excess_cell σ m b r α).trans_le (h T m o x)⟩)).trans (add_le_add_right ?_ _)
  grw [(Nat.ceil_lt_add_one (by positivity)).le]
  field_simp; linarith

theorem rank_sub_height_le_excess (m : T ∈ v.frames) (w : 0 ≤ T.width) (b : v.Subbundle₃ B) (o : On T.sitesᶜ B) (l : L ≤ σ (T.K 0)) (n : On T.sites L) :
    rk B * (rk (T.K 0) - rk L) - v.ht B * T.unit ≤ exc (σ (v.Γ T B)) (L.pow ι) := by
  have f := v.mem_field_of_bdl b
  grw [excess_eq_rank_sub_rank_inf₂, rk_Γ_inf_le σ m f o l n, σ.rk_eq (v.const_Γ T B), v.rk_Γ m (v.dom_iff.2 ⟨f, o⟩), T.rk_K_of_le (by simpa), Divisor.mass_zero]
  nlinarith [v.le_ht b T.width, T.unit_pos]

theorem excess_perm (g : Equiv.Perm Site) (T : Frame Ω G P) (B : Ω.Sub ι) (L : Ω'.Sub Unit) :
    exc (σ (v.Γ (T.move g) (perm g B))) ((perm g L).pow ι) = exc (σ (v.Γ T B)) (L.pow ι) := by
  rw [v.Γ_move, σ.map_perm g (v.const_Γ T B), ← Lax.map_pow, Emb.excess_hom_eq]

omit [Complete Ω] [IsRich Ω] in
theorem move_eq {g : Equiv.Perm Site} (f : ∀ s ∈ T.sites, g s = s) : T.move g = T :=
  Frame.ext (funext fun E => On.fixed (T.on_K E) f) rfl rfl (Site.image_of_fix f)

theorem sharp {B : Ω.Sub Unit} (b : v.Subbundle₃ B) (hε : 0 < ε) : ∀ᶠ T in wide v, ∀ {Ω' : Lin} [Tensor Ω'] (σ : PartialFieldEmb v.const Ω') (L), L ≤ σ (T.K 0) →
    On T.sites L → (rk B - 2 * ε) * (rk (T.K 0) - rk L) - 2 * ε * T.unit ≤ exc (σ (v.Γ T B)) L := by
  obtain big | small := le_total (rk B) ε
  · filter_upwards [wide_mem v] with T m Ω' _ σ L l _
    nlinarith [σ.rk_eq (v.const_K_zero m) ▸ rk_mono l, exc_nonneg (σ (v.Γ T B)) L, T.unit_pos]
  obtain ⟨R, c, o⟩ := exists_on B
  obtain ⟨g, cp, -⟩ := exists_copies ℕ Set.countable_empty c c (by simp)
  obtain ⟨j, r, lo, hi, hr, hh⟩ := Fibres.exists_level (v.ht B) (v.ht_nonneg b) hε small (rk_le_one B)
  have b' i := (v.subbundle_perm (g i)).2 b
  have I := cp.indep o o
  filter_upwards [wide_sorted b' I (fun _ => Emb.rk_eq ..) (fun _ => v.ht_perm ..) hi hε, wide_mem v, wide_width v 0, wide_disjoint v c,
    wide_disjoint v (Set.countable_iUnion fun i => c.image (g i))] with T hk m w d d' Ω' _ σ L l n
  rw [Set.disjoint_iUnion_right] at d'
  have u := T.unit_pos
  have z := sub_nonneg.2 (σ.rk_eq (v.const_K_zero m) ▸ rk_mono l)
  have a := rank_sub_height_le_excess σ m w (Class.sorted _ (j := j + 1) (k := r) fun i _ => b' i) (Class.sorted _ fun i _ => On.compl (On.image o _) (d' i)) l n
  have h := ((ht_sorted b' I (fun _ => Emb.rk_eq ..) fun _ => v.ht_perm ..).2 j r).trans hh
  set S := fun i => σ (v.Γ T (perm (g i) B))
  have e := sorted_rel (X := fun i => v.Γ T (perm (g i) B)) (Y := S) (j := j + 1) (fun X Y => v.const X ∧ σ X = Y) (by simp) (by simp)
    (by simp +contextual [Class.sup]) (by simp +contextual [Class.inf]) (fun _ _ => ⟨v.const_Γ .., rfl⟩) r
  rw [← σ.exc_apply_apply (v.const_Γ ..) e.1, e.2] at hk
  have one : (1 - ε) * (rk (T.K 0) - rk L) - 2 * ε * T.unit ≤ exc (sorted S (j + 1) r) L := by
    grw [pow_unit, excess_triangle₄ _ (sorted S (j + 1) r) L, cp.rk_sorted o] at a
    nlinarith
  have same i : exc (S i) L = exc (σ (v.Γ T B)) L := by
    obtain ⟨k, f, e⟩ := Site.exists_glue₂ T.countable c 1 (g i) d (by simpa using d' i)
    simpa [move_eq f, On.fixed n f, On.congr o e] using excess_perm σ k T B L
  have two : r * exc (sorted S (j + 1) r) L ≤ (j + 1) * exc (σ (v.Γ T B)) L := calc
    _ = ∑ _ ∈ range r, exc (sorted S (j + 1) r) L := by simp
    _ ≤ ∑ a ∈ range r, exc (sorted S (j + 1) (a + 1)) (sorted (fun _ => L) (j + 1) (a + 1)) :=
      sum_le_sum fun a h => excess_mono₃ (sorted_antitone _ _ (mem_range.1 h)) (sorted_le (by simp) a.succ_pos)
    _ ≤ _ := by grw [sum_le_sum_of_subset_of_nonneg (range_mono hi) (by simp), sum_excess_sorted_le₂]; simp [same]
  have three : (rk B - ε) * exc (sorted S (j + 1) r) L ≤ exc (σ (v.Γ T B)) L :=
    le_of_mul_le_mul_left (a := (j + 1 : ℝ)) (by nlinarith [exc_nonneg (sorted S (j + 1) r) L]) (by positivity)
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left one (by linarith)).trans three)
  have : 0 ≤ (1 - rk B + ε) * (ε * (rk (T.K 0) - rk L + 2 * T.unit)) := mul_nonneg (by linarith [rk_le_one B]) (by positivity)
  linarith

theorem Γ_pack_le (m : T ∈ v.frames) (b : v.dom T B) {Φ : Ω.Sub (ι ⊕ Unit)} (p : IsPacking Φ) (c : v.const Φ) (o : On T.sitesᶜ Φ) :
    v.Γ T (pack Φ B) ≤ pack Φ (v.Γ T B) := fun y h => by
  have d : v.dom T Φ := v.dom_iff.2 ⟨v.const_le c, o⟩
  have := v.Γ_le T _ h
  rw [← p.packs.pack_pow (On.indep_compl (T.on_K 0) o).symm] at this
  obtain ⟨x, t, r⟩ := mem_pack.1 this
  refine mem_pack.2 ⟨x, v.Γ_mono T ((p.packs.unpack_pack B).le.trans inf_le_left) (v.map_Γ_le T _ _ (mem_map.2 ⟨Sum.elim x y, ?_, by simp⟩)), r⟩
  rw [v.Γ_inf m d (Class.comap _ (Class.pack _ d b)), v.Γ_comap m (Class.pack _ d b), v.Γ_const m c o]
  have := v.Γ_le T _ h
  simp_all [-pow_unit]

theorem enough (b : v.Subbundle₃ B) (hε : 0 < ε) : ∀ᶠ T in wide v, ∀ {Ω' : Lin} [Tensor Ω'] (σ : PartialFieldEmb v.const Ω') (L), L ≤ σ (T.K 0) →
    On T.sites L → (rk B - ε) * (rk (T.K 0) - rk L) - ε * T.unit ≤ exc (σ (v.Γ T B)) (L.pow ι) := by
  cases isEmpty_or_nonempty ι
  · filter_upwards [wide_mem v] with T m Ω' _ σ L l _
    have : rk B ≤ 0 := by simpa using rk_le_card B
    nlinarith [σ.rk_eq (v.const_K_zero m) ▸ rk_mono l, exc_nonneg (σ (v.Γ T B)) (L.pow ι), T.unit_pos]
  have pos : (0 : ℝ) < Nat.card ι := Nat.cast_pos.2 Nat.card_pos
  obtain ⟨R, c, o⟩ := exists_on B
  obtain ⟨Φ, p, k, oΦ⟩ := v.rich.ample.exists_packing ι c
  filter_upwards [sharp (v.Subbundle₃.pack (v.const_iff.1 k).1 b) (ε := ε / 2 / Nat.card ι) (by positivity), wide_mem v, wide_off v Φ, wide_off v B]
    with T H m t t' Ω' _ σ L l n
  have cΓ := v.const_Γ T B
  let x : GaussianFoundations.PPoint v.const.toClass v.const.toClass Ω' := PPoint.Extends.toFound (x := σ.toPPoint) (σ := σ) ⟨le_rfl, fun _ => rfl⟩
  have p' : IsPacking (σ Φ) := x.isPacking k p
  have q : σ (pack Φ (v.Γ T B)) = pack (σ Φ) (σ (v.Γ T B)) := x.map_pack_const k cΓ
  have := on_const σ k t
  have e := p'.excess_pack_eq_div_card (X := σ (v.Γ T B)) (X' := L.pow ι) (by sites [on_const σ k oΦ, on_const σ cΓ (v.on_Γ T o)]) (by sites)
  rw [p'.packs.pack_pow (by sites), pow_unit, ← q] at e
  have a := H σ L l n
  grw [σ.mono (v.const_Γ ..) (Class.pack _ k cΓ) (Γ_pack_le m (v.dom_iff.2 ⟨v.mem_field_of_bdl b, t'⟩) p k t), e, p.rk_pack (by sites), le_div_iff₀ pos] at a
  exact a.trans_eq' (by field_simp)

theorem fill (b : v.Subbundle₃ B) (M : ℝ) (p : 0 < ε) : ∃ W, ∀ T ∈ v.frames, W ≤ T.width → On T.sitesᶜ B → ∀ {Ω' : Lin} [Tensor Ω'] (σ : PartialFieldEmb v.const Ω') (L),
    L ≤ σ (T.K 0) → On T.sites L → rk (T.K 0) - rk L ≤ M * T.unit → rk B * (rk (T.K 0) - rk L) - ε * T.unit ≤ exc (σ (v.Γ T B)) (L.pow ι) := by
  obtain ⟨δ, q, s⟩ := exists_pos_mul_lt p (M + 1)
  obtain ⟨W, R, c, h⟩ := enough b q
  refine ⟨W, fun T m w o Ω' _ σ L l n r => ?_⟩
  obtain ⟨S, d, k, o⟩ := On.exists_countable o
  obtain ⟨g, f, d⟩ := exists_copy k T.countable c (Set.subset_compl_iff_disjoint_right.1 d)
  have := h (T.move g) (v.move_mem m g) w d.symm σ (perm g L) (by simpa [σ.map_perm g (v.const_K_zero m)]) (On.image n g)
  rw [← excess_perm σ g, On.fixed o f]
  simp only [Frame.move_K, Emb.rk_eq, Frame.move_unit] at this
  nlinarith [T.unit_pos]

end Maass.Curve.Remainder
