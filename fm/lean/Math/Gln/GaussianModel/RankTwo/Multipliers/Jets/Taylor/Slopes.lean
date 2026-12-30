import Gln.GaussianModel.RankTwo.Multipliers.Jets.Taylor.HammingFactors
import Gln.GaussianModel.RankTwo.Multipliers.Jets.Taylor.ConstantComplements
import Gln.GaussianModel.RankTwo.TameSystems.Norm.OptimalPerturbation

namespace RankTwoForms.Taylor
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Topology Finset Equiv Binomial

theorem eventually_large_sum_products_small_share {Ω Ω' : Lin} [Tensor Ω] [Tensor Ω'] {F : SubField Ω} (φ : PartialFieldEmb F Ω') {Z : ℕ → Ω.Sub Unit} {A : Ω'.Sub Unit} {d v ε : ℝ} (z : ∀ j, F (Z j))
    (anti : Antitone Z) (pos : 0 < exc ⊤ A) (sum : ∀ J, ∑ j ∈ range J, rk (Z (j + 1)) / exc ⊤ A ≤ d) (l : d < v) (e : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ (T) (g : ℕ → Perm Site), Copies ∅ T g → (∀ j, On T (Z j)) → On T A → ∀ J, ∃ U : Ω.Sub Unit, (∀ P : Class Ω, (∀ i j, P (perm (g i) (Z j))) → P U) ∧
      exc (φ U) ((range m).sup fun i => perm (g i) A) ≤ ε * exc ⊤ A ^ m ∧
      ∀ I ⊆ range m, ∀ f : ℕ → ℕ, (∀ i ∈ I, f i ≤ J) → v * m < ∑ i ∈ I, (f i : ℝ) → I.inf (fun i => perm (g i) (Z (f i))) ≤ U := by
  let p (j) := rk (Z (j + 1)) / exc ⊤ A
  have p0 (j) : 0 ≤ p j := div_nonneg (rk_nonneg _) pos.le
  obtain ⟨γ, γ0, rfl⟩ : ∃ γ > 0, v = d + 2 * γ := ⟨(v - d) / 2, by linarith, by ring⟩
  obtain ⟨t, tail⟩ := (summable_of_sum_range_le p0 sum).vanishing (Iio_mem_nhds (show 0 < γ * ε / 2 by positivity))
  obtain ⟨θ, θ0, small⟩ := Degree.exists_small (fun θ => #t * θ) (b := γ) (by simpa)
  filter_upwards [((tendsto_hoeffding θ0).const_mul (#t : ℝ)).eventually_lt_const (u := ε / 2) (by simpa), eventually_gt_atTop 0] with m few m0 T g c oz oa J
  let X (q : ℕ × ℕ) := perm (g q.2) (Z (q.1 + 1))
  have x (q) : F (X q) := F.perm_mem _ (z _)
  have share (j) : exc (φ (Z (j + 1))) A ≤ p j * exc ⊤ A := (excess_le_rk₂ ..).trans ((φ.rk_eq (z _)).trans (div_mul_cancel₀ _ pos.ne').symm).le
  refine ⟨t.sup (fun j => atLeast (range m) (fun i => X (j, i)) ⌈(p j + θ) * m⌉₊) ⊔ atLeast ((range J \ t) ×ˢ range m) X ⌈γ * m⌉₊,
    fun P h => Class.sup _ (Class.finsetSup _ fun _ _ => Class.atLeast _ fun _ _ => h ..) (Class.atLeast _ fun _ _ => h ..), ?_, fun I sub f le large => ?_⟩
  · rw [φ.map_sup (Class.finsetSup _ fun _ _ => Class.atLeast _ fun _ _ => x _) (Class.atLeast _ fun _ _ => x _), φ.map_finsetSup fun _ _ => Class.atLeast _ fun _ _ => x _,
      ← add_halves ε, add_mul]
    have ρ := pow_pos pos m
    refine (excess_sup_le₂ ..).trans (add_le_add (le_trans ?_ (mul_le_mul_of_nonneg_right few.le ρ.le)) ?_)
    · refine (apply_sup_le_sum (f := (exc · _)) (excess_eq_zero₂.2 bot_le) (excess_sup_le₂ ..) t).trans ((sum_le_card_nsmul _ _ _ fun j _ => ?_).trans_eq (by rw [nsmul_eq_mul, mul_assoc]))
      rw [emb_atLeast _ fun _ => x _]
      simpa only [X, φ.map_perm _ (z _)] using hoeffding_exc_atLeast_le c (φ.on (z _) (oz _)) oa pos (share j) θ0.le (Nat.le_ceil _)
    · have one (j i) (h : i ∈ range m) : exc (φ (X (j, i))) ((range m).sup fun i => perm (g i) A) ≤ p j * exc ⊤ A ^ m := by
        have off : On (g i '' T)ᶜ (((range m).erase i).sup fun i => perm (g i) A) := Class.finsetSup _ fun j n => On.compl (On.image oa _) (c.pairwise (ne_of_mem_erase n).symm)
        have eq {C : Ω'.Sub Unit} (o : On T C) := excess_inf_sup_of_on_compl₂ (On.image o (g i)) (On.image oa (g i)) (Class.top _) off
        simp only [inf_top_eq, ← sup_insert (f := fun i => perm (g i) A), insert_erase h, Emb.excess_hom_eq] at eq
        have top := eq (Class.top _)
        rw [show perm (g i) (⊤ : Ω'.Sub Unit) = ⊤ by simp, ← Sys.rank_sys, sys_copies c oa, Sys.rank_pow, Sys.rank_sys] at top
        rw [φ.map_perm _ (z _), eq (φ.on (z _) (oz _)), top, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (share j) (exc_nonneg ..)
      rw [emb_atLeast _ x]
      refine le_of_mul_le_mul_left (a := γ * m) ((mul_le_mul_of_nonneg_right (Nat.le_ceil _) (exc_nonneg ..)).trans ((mul_excess_atLeast_le ..).trans ?_)) (by positivity)
      rw [sum_product]
      refine (sum_le_sum fun j _ => sum_le_sum (one j)).trans ?_
      simp only [sum_const, card_range, nsmul_eq_mul, ← mul_sum, ← sum_mul]
      linarith [mul_le_mul_of_nonneg_left (le_of_lt (tail (range J \ t) sdiff_disjoint)) (show 0 ≤ m * exc ⊤ A ^ m by positivity)]
  · contrapose! large
    have a (j) (h : j ∈ t) : #{i ∈ I | j < f i} ≤ (p j + θ) * m := le_of_not_ge fun l => large <| le_sup_of_le_left <| le_sup_of_le h <|
      le_trans (Finset.le_inf fun i m => inf_le_of_le (mem_filter.1 m).1 ((perm _).mono (anti (mem_filter.1 m).2))) (inf_le_atLeast ((filter_subset ..).trans sub) (Nat.ceil_le.2 l))
    have b : #{q ∈ (range J \ t) ×ˢ I | q.1 < f q.2} ≤ γ * m := le_of_not_ge fun l => large <| le_sup_of_le_right <|
      le_trans (Finset.le_inf fun i m => inf_le_of_le (mem_product.1 (mem_filter.1 m).1).2 ((perm _).mono (anti (mem_filter.1 m).2)))
        (inf_le_atLeast ((filter_subset ..).trans (product_subset_product_right sub)) (Nat.ceil_le.2 l))
    have count : ∑ i ∈ I, f i = ∑ j ∈ t, #{i ∈ I | j < f i} + #{q ∈ (range J \ t) ×ˢ I | q.1 < f q.2} := by
      simp only [card_filter, sum_product]
      rw [← sum_union disjoint_sdiff, sum_comm]
      exact sum_congr rfl fun i m => by rw [← card_filter, show {j ∈ t ∪ range J \ t | j < f i} = range (f i) by grind, card_range]
    obtain ⟨J', big⟩ := t.exists_nat_subset_range
    have s := (sum_le_sum_of_subset_of_nonneg big fun j _ _ => p0 j).trans (sum J')
    replace a := sum_le_sum a
    rw [← sum_mul, sum_add_distrib, sum_const, nsmul_eq_mul] at a
    rw [← Nat.cast_sum, count]; push_cast
    nlinarith [m.cast_nonneg (α := ℝ)]

variable {K : Ground} {E : Sys (Fun K.k)} {u : ℕ → ℕ} {X : ℕ → Sys (Fun K.k)} (J : Taylor E u X) {A : ℕ → (Fun K.k).Sub Unit} {β C v ε : ℝ}

theorem eventually_step {i} (e : K.S.Fixed E) (l : (K.S.cls E).1 i < v) (p : 0 < ε) : ∀ᶠ m : ℕ in atTop, ∀ {X H N A R Λ}, IsTaylor E X m H N A →
    X.Over K.S.V.const K.S.V.field → IsMinimiser K.S.V.const Λ N A R → ∀ r, letI B := (K.S.V.height i).emb (H r ⊔ R)
      Bdl B ∧ exc B (step ⊥ B (-(v * m))) ≤ ε * (Λ * exc N A) := by
  by_cases! n : ∀ Y, sys ⊤ Y ≠ E
  · exact .of_forall fun _ _ _ _ _ _ _ ⟨_, _, _, Y, _, _, _, _, _, _, _, h, _⟩ => (n Y h).elim
  obtain ⟨Y, rfl⟩ := n
  obtain ⟨-, y, pos, sub⟩ := Surf.fixed_sys.1 e
  rw [e.cls_fst_sys, top_inf_eq] at l
  have bdl := (top_inf_eq Y ▸ sub).2 i
  generalize K.S.V.height i = h at l bdl ⊢
  have q := isSubbundlePair_bot bdl
  obtain ⟨η, η0, rfl⟩ : ∃ η > 0, v = ht (h.emb Y) / exc ⊤ Y + 2 * η := ⟨(v - ht (h.emb Y) / exc ⊤ Y) / 2, by linarith, by ring⟩
  let j := h.emb.after (Fun.const K.k) fun _ _ X => h.le (const_mem K X)
  obtain ⟨G, mem, top, anti, split, sum⟩ := exists_complements j.rich_range (by rintro _ _ _ ⟨X, -, rfl⟩; exact h.neutral (const_mem K X)) bdl
    (K.S.V.rich.compatible_with_map h.emb h.le (fun _ _ X m => by obtain ⟨X, -, rfl⟩ := K.S.const_eq.le m; exact j.range_self X) y (le_baseConstants_of_swaps K.S.V.swaps y)) η0.le
  have (j : ℕ) : ∃ Z, K.S.V.field Z ∧ h.emb Z = G j ⊓ h.emb Y := by
    obtain ⟨X, -, e⟩ := mem j
    exact ⟨_, Class.inf _ (h.le (const_mem K X)) y, e ▸ h.emb.map_inf (h.le (const_mem K X)) y⟩
  choose Z fz ez using this
  obtain ⟨L, ⟨z⟩⟩ : ∃ L, Nonempty (Centre K L) := ⟨_, ⟨K.centre⟩⟩
  have rank : exc ⊤ (Fun.map z.emb Y) = exc ⊤ Y := by simp [excess_eq_rank_sub_rank_inf₂]
  filter_upwards [eventually_large_sum_products_small_share (((Fun.const L.k).toPartialFieldEmb ⊤).comp z.value fun _ _ _ _ => trivial) fz
    (fun a b l => (h.emb.le_iff (fz b) (fz a)).1 (by rw [ez, ez]; exact inf_le_inf_right _ (anti l))) (rank ▸ pos) (d := ht (h.emb Y) / exc ⊤ Y / η) (fun J => by
      rw [← sum_div, rank, div_right_comm]; gcongr
      exact (le_div_iff₀' η0).2 (by simpa [← ez, fz] using sum J)) (lt_add_one _) p] with m bad X H N A R Λ t x min r
  obtain ⟨W, w, oz⟩ := exists_on_family Z
  obtain ⟨g, S, T, V, D, c, sub, oy, rfl, rfl, -, -, F⟩ := t.extend (D := ⊥) e.over.exists.choose_spec x min w (by simp) (by simp)
  replace oz (j) := On.mono (oz j) sub
  obtain ⟨J, large⟩ := exists_nat_gt ((ht (h.emb Y) / exc ⊤ Y / η + 1) * m)
  obtain ⟨U, cl, small, bad⟩ := bad T g c oz (SitedFieldEmbedding.on _ oy) J
  have fu : K.S.V.field U := cl _ fun _ _ => K.S.V.field.perm_mem _ (fz _)
  have fn := h.le min.source
  have fr := h.le min.mem
  have fy (i) := (F.factor i).1
  have first := F.excess_le_centre (B := ⊥) z (z.value.on fu (cl _ fun i j => On.compl (On.image (oz j) _) (F.apart i))) (by simp)
  rw [bot_sup_eq, ← z.value.map_inf fu fn, z.value.exc_apply_apply (Class.inf _ fu fn) fr, ← h.emb.exc_apply_apply (Class.inf _ fu fn) fr, h.emb.map_inf fu fn] at first
  rw [h.emb.map_sup (Class.inf _ (Class.atLeast _ fun i _ => fy i) fn) fr, h.emb.map_inf (Class.atLeast _ fun i _ => fy i) fn, emb_atLeast _ fy]
  simp only [h.emb.map_perm _ y]
  have bn := h.neutral min.source
  have on := h.emb.on fn F.on_source
  have b := Bdl.sup (Bdl.inf (Class.atLeast (s := range m) (k := r) _ fun i _ => (subbundle_perm_iff (g i)).2 bdl) bn.1) (h.neutral min.mem).1
  have good {X} {a} (x : Bdl X) (s : SlopesGe 0 ⊥ X a) (l : -((ht (h.emb Y) / exc ⊤ Y + 2 * η) * m) ≤ a) := (s.mono l).le_step (isSubbundlePair_bot b) (isSubbundlePair_bot x) bot_le
  have rel := good (h.neutral min.mem).1 (slopesGe_neutral (h.neutral min.mem) _) (neg_nonpos.2 (by have := ht_nonneg bdl; positivity)) le_sup_right
  refine ⟨b, (excess_mono₃ (c := _ ⊔ h.emb U ⊓ h.emb N) (sup_le ?_ (le_sup_of_le_left rel)) le_rfl).trans ((excess_sup_le₂ ..).trans ?_)⟩
  · let P (j : ℕ) := if j < J then step ⊥ (h.emb Y) (-((j + 1) * η)) ⊓ h.emb (Z j) else h.emb (Z j)
    have os (a) := on_step q (Class.bot _) (h.emb.on y oy) a
    have all (j) (l : j ≤ J) : h.emb (Z j) ≤ (range (J + 1)).sup P := by
      induction l using Nat.decreasingInduction with
      | self => exact le_sup_of_le (self_mem_range_succ J) (by simp [P])
      | of_succ j l ih =>
        rw [ez] at ih ⊢
        exact (split j).trans (sup_le (le_sup_of_le (b := j) (by grind) (by simp only [P, l, ite_true, ez]; have := step_le q (-((j + 1) * η)); order)) ih)
    replace all := all 0 J.zero_le
    rw [ez, top, top_inf_eq] at all
    have := finsetSup_inf_pow (s := powersetCard r (range m)) fun I _ => Indep.finsetInf (s := I) fun i _ => (On.indep on (On.image (h.emb.on y oy) (g i)) (F.apart i)).symm
    simp only [pow_unit] at this
    refine this.le.trans (Finset.sup_le fun I mem => (inf_comm ..).le.trans ?_)
    obtain ⟨sub, card⟩ := mem_powersetCard.1 mem
    refine le_trans (inf_le_inf_left _ (inf_mono_fun fun i _ => by simpa only [Hom.map_finsetSup] using (perm (g i)).mono all))
      (inf_sup_le (s := range (J + 1)) (X := fun i j => perm (g i) (P j)) c.pairwise (fun i j => On.image (by
        have := h.emb.on (fz j) (oz j); dsimp only [P]; split; exacts [Class.inf _ (os _) this, this]) _) (fun i _ => On.compl on (F.apart i).symm) fun f le => ?_)
    by_cases! s : (ht (h.emb Y) / exc ⊤ Y / η + 1) * m < ∑ i ∈ I, (f i : ℝ)
    · have := h.emb.mono (Class.finsetInf _ (by simp [fz])) fu (bad I sub f (by grind) s)
      rw [h.emb.map_finsetInf (by simp [fz])] at this
      refine le_sup_of_le_right (le_inf (inf_le_right.trans (le_trans (inf_mono_fun fun i _ => ?_) this)) inf_le_left)
      rw [h.emb.map_perm _ (fz _)]; exact (perm _).mono (by dsimp only [P]; split <;> simp)
    · have lt (i) (m : i ∈ I) : f i < J := Nat.cast_lt.1 (((single_le_sum (f := fun i => (f i : ℝ)) (by simp) m).trans s).trans_lt large)
      let Q (i) := perm (g i) (step ⊥ (h.emb Y) (-((f i + 1) * η)))
      have bq (i) : Bdl (Q i) := (subbundle_perm_iff _).2 (bundle_step q _)
      have ge := slopesGe_inf c.pairwise (fun i => On.image (os _) _) bq (a := fun i => -((f i + 1) * η))
        (fun i => by simpa using (alike_perm (g i) (subquotient_left_step q _)).ge (slopesGe_step q _)) I
      refine le_sup_of_le_left (le_trans (inf_le_inf_left _ (inf_mono_fun fun i m => (perm _).mono (by simp [P, lt i m]))) (good (Bdl.inf bn.1 (Class.finsetInf _ fun i _ => bq i))
        ((adds_sub_sub bn.1 (Class.finsetInf _ fun i _ => bq i) (Indep.finsetInf fun i _ => (On.indep on (On.image (os _) _) (F.apart i)).symm).symm).ge (slopesGe_neutral bn _) ge) ?_
        (le_sup_of_le_left (le_inf (inf_le_right.trans ((inf_mono_fun fun i _ => (perm _).mono (step_le q _)).trans (inf_le_atLeast sub card.ge))) inf_le_left))))
      have n : (#I : ℝ) ≤ m := Nat.cast_le.2 (by simpa using card_le_card sub)
      have := mul_le_mul_of_nonneg_right (add_le_add s n) η0.le
      simp only [sum_neg_distrib, ← sum_mul, sum_add_distrib, sum_const, nsmul_one, zero_add, neg_le_neg_iff]
      exact this.trans_eq (by field_simp; ring)
  · rw [excess_self₃, zero_add, F.rank, ← Sys.rank_sys ⊤ (Finset.sup ..), sys_copies c oy]
    refine (excess_mono₃ le_rfl rel).trans (first.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_trans ?_ small) (exc_nonneg N D)) min.nonneg).trans_eq (by simp [rank]; ring)))
    simp

theorem slopes (e : K.S.Fixed E) (o : K.S.V.family.Over fun n => sys (J.source n) (A n)) (b : ∀ᶠ n in hyperfilter ℕ, J.unit n ≤ C * exc (J.source n) (A n))
    (d : ∀ ε > 0, ∀ᶠ n in hyperfilter ℕ, dist (J.source n ⊓ A n) (J.ker β n) ≤ ε * J.unit n) : letI Y (n) := sys (J.source n) (A n)
    (K.scaled u).Rational Y ∧ (∀ i, (K.scaled u).deg Y i ≤ C * (K.S.cls E).1 i) ∧ ∀ i, ∀ v > (K.S.cls E).1 i, (K.scaled u).lower Y i v ≤ 0 := by
  replace o : (K.scaled u).Over fun n => sys (J.source n) (A n) := o
  have pos {i v} (l : (K.S.cls E).1 i < v) : 0 ≤ v := by
    obtain ⟨N, A, rfl⟩ := E.exists_rep
    exact le_trans (e.cls_fst_sys i ▸ div_nonneg (ht_nonneg ((Surf.fixed_sys.1 e).2.2.2.2 i)) (exc_nonneg ..)) l.le
  have key {i v ε} {Λ : ℝ} (l : (K.S.cls E).1 i < v) (p : 0 < ε) (z : 0 ≤ Λ) : ∀ᶠ n in hyperfilter ℕ,
      (K.S.V.height i).tilt (sys (J.source n) (A n)) (Λ * (K.scaled u).unit n) ≤ C * (v + 2 * ε * Λ) * (K.scaled u).unit n ∧
      (v ≤ Λ → (K.scaled u).termTail false (fun n => sys (J.source n) (A n)) i v Λ n ≤ 4 * ε * Λ * C) := by
    filter_upwards [J.top.eventually (eventually_step e l p), J.isTaylor, J.over, J.isMinimiser, o, b, d ε p, J.top.eventually_ge_atTop 1,
      J.ker_mem e.over.exists.choose_spec, J.eventually_exc_source_rel_le_unit] with n s t x min o b d one k corank
    obtain ⟨-, a, ρ⟩ := Sys.over_sys.1 o
    have unit : (K.scaled u).unit n = u n := by simpa using one
    have u0 : (0 : ℝ) < u n := Nat.cast_pos.2 one
    have v0 := mul_nonneg (pos l) u0.le
    replace s := s t x min ⌈β * u n⌉₊
    simp only [Varieties.termTail, unit]
    change _ ∧ (_ → ((K.S.V.height i).tilt _ _ - Norms.skew (K.S.V.height i) _ _ _) / _ ≤ _)
    generalize K.S.V.height i = h at s ⊢
    change Bdl (h.emb (J.ker β n)) ∧ exc (h.emb (J.ker β n)) (step ⊥ (h.emb (J.ker β n)) _) ≤ ε * J.unit n at s
    have q := isSubbundlePair_bot s.1
    have fn := h.le min.source
    have r := h.neutral min.mem
    have rel := ((slopesGe_neutral r ⊥).mono (neg_nonpos.2 v0)).le_step q (isSubbundlePair_bot r.1) bot_le (h.emb.mono (h.le min.mem) (k β).1 le_sup_right)
    have le := (step_le q (-(v * u n))).trans (h.emb.mono (k β).1 fn (k β).2)
    have near : dist (step ⊥ (h.emb (J.ker β n)) (-(v * u n))) (h.emb (J.source n) ⊓ h.emb (A n)) ≤ 2 * ε * (C * exc (J.source n) (A n)) := by
      refine (dist_triangle_right _ _ (h.emb (J.ker β n))).trans ?_
      rw [dist_of_le (step_le q _), ← excess_of_ge₂ (step_le q _), ← h.emb.map_inf fn a, h.emb.dist_eq (Class.inf _ fn a) (k β).1]
      nlinarith [s.2]
    replace near := mul_le_mul_of_nonneg_left near (mul_nonneg z u0.le)
    rw [h.tilt_sys fn a, Norms.skew_sys h fn a, ← sub_div, div_le_iff₀ ρ, div_le_iff₀ u0, div_le_iff₀ ρ]
    refine ⟨(tiltHt_le (by positivity) (bundle_step q (-(v * u n))) _).trans ?_, fun l => (Norms.tiltHt_le_tailHt (h.neutral min.source) inf_le_left
      ⟨bundle_step q _, (h.neutral min.source).1, le⟩ v0 (by gcongr) false).trans ?_⟩
    · have := slopesGe_zero.1 (slopesGe_step q _) _ r.1 bot_le rel
      rw [← excess_of_ge₂ rel, r.2] at this
      linarith [mul_le_mul_of_nonneg_left ((excess_mono₃ le le_rfl).trans ((h.emb.exc_apply_apply fn (h.le min.mem)).trans_le (corank.trans b))) v0]
    · have : Norms.tailHt false _ (h.emb (J.source n)) (v * u n) = 0 := (slopesGe_step q (-(v * u n))).h1_eq (subquotient_left_step q _) (by simp)
      linarith
  obtain ⟨r, deg⟩ := o.rational (a := fun i => C * (K.S.cls E).1 i) fun i Λ => Degree.le_of_small (fun ε => C * ((K.S.cls E).1 i + ε + 2 * ε * Λ)) fun ε p =>
    o.tilt_le Λ.cast_nonneg ((key (lt_add_of_pos_right _ p) p Λ.cast_nonneg).mono fun _ h => h.1)
  refine ⟨r, deg, fun i v l => le_of_tendsto (r.tendsto_tilt_sub false i (pos l)) ((tendsto_natCast_atTop_atTop.eventually_ge_atTop v).mono fun Λ le => ?_)⟩
  exact Degree.le_of_small (fun ε => 4 * ε * Λ * C) fun ε p => le_of_tendsto (o.tendsto_termTail false i (pos l) Λ.cast_nonneg) ((key l p Λ.cast_nonneg).mono fun _ h => h.2 le)

end RankTwoForms.Taylor
