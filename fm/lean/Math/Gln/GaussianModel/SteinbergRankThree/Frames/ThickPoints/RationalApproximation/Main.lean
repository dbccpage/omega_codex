import Gln.GaussianModel.SteinbergRankThree.Frames.ThickPoints.RationalApproximation.WideProduct
import Gln.GaussianModel.SteinbergRankThree.Frames.TightSystems.Powers

namespace SteinbergRankThree.FreeModuleBetweenJets
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Surface.Var

theorem exists_small_drop {x : ℕ → ℝ} {J : ℕ} {η : ℝ} (h : x 0 - x (2 * J) < J * η) : ∃ j, j + 2 ≤ 2 * J ∧ x j ≤ x (j + 2) + η := by
  have := Finset.sum_range_sub' (fun i => x (2 * i)) J
  obtain ⟨i, m, l⟩ := Finset.exists_lt_of_sum_lt (g := fun _ => η) (this.trans_lt (by simpa using h))
  exact ⟨2 * i, by grind, by rw [mul_add] at l; linarith⟩

theorem abs_sub_le {a r x y q q' c η ε : ℝ} (a₀ : 0 ≤ a) (a₁ : a ≤ r) (p : 0 < r) (pc : 0 < c) (e : 0 ≤ η) (small : 34 * η ≤ c * ε) (large : c * r ≤ 2 * x)
    (h₁ : y ≤ q * a + 8 * η) (h₂ : q * r ≤ x + 8 * η) (h₃ : q' * a ≤ y + 8 * η) (h₄ : x ≤ q' * r + 9 * η) : |a - r / x * y| ≤ ε := by
  have px : 0 < x := by linarith [mul_pos pc p]
  have : 0 ≤ ε := le_of_mul_le_mul_left (by linarith) pc
  have : 17 * η * r ≤ ε * x := by nlinarith
  rw [show a - r / x * y = (a * x - r * y) / x by field_simp, abs_div, abs_of_pos px, div_le_iff₀ px, abs_le]
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left a₁ e, mul_nonneg e p.le]

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P} {v : S.Var}
  {Φ : Type} [Group Φ] [TopologicalSpace Φ] {α : Profile G} {B : Ω.Sub Unit} {U : Set Site} {s : Finset Φ} {δ w : ℝ}

theorem cut_top_le {Z : ℝ → Ω.Sub Unit} (e : S.IsCell α) (b : v.field B) (z : Monotone Z) : cut v α Z B ⊤ ≤ exc ⊤ B :=
  (intervalIntegral.integral_mono zero_le_one (Flags.integrable monotone_const ((v.monotone_shade e b).sup z) 0 1) (v.integrable_excess_shade e b ⊤ 0 1)
    fun _ => excess_mono₃ le_rfl le_sup_left).trans ((v.integral_excess_shade_le e b ⊤).trans (v.acts_const_left e b (Class.top _)).le)

theorem exists_powers {F : SubField Ω} (b : F B) (p : 0 < exc ⊤ B) (c : U.Countable) : ∃ (N : ℕ → Ω.Sub Unit) (W : ℕ → Set Site),
    (∀ j, (W j).Countable ∧ Disjoint U (W j) ∧ F (N j) ∧ On (W j) (N j) ∧ 0 < exc ⊤ (N j)) ∧
      ∀ j, ∃ g, N (j + 1) = perm g B ⊔ N j ∧ On (W (j + 1) \ W j) (perm g B) := by
  let Q := {q : Ω.Sub Unit × Set Site // q.2.Countable ∧ Disjoint U q.2 ∧ F q.1 ∧ On q.2 q.1 ∧ 0 < exc ⊤ q.1}
  have (q : Q) : ∃ (r : Q) (g : _), r.1.1 = perm g B ⊔ q.1.1 ∧ On (r.1.2 \ q.1.2) (perm g B) := by
    obtain ⟨⟨N, W⟩, w, d, n, o, q⟩ := q
    obtain ⟨_, _, V, k, e, -, on, eq⟩ := (sys ⊤ B).exists_off (c.union w)
    obtain ⟨g, -, rfl⟩ := sys_eq_iff.1 eq.symm
    rw [Set.disjoint_union_left] at e
    refine ⟨⟨(perm g B ⊔ N, V ∪ W), k.union w, e.1.union_right d, Class.sup _ (F.perm_mem g b) n, Class.sup _ (On.inl on) (On.inr o), ?_⟩, g, rfl,
      On.mono on (Set.subset_sdiff.2 ⟨Set.subset_union_left, e.2.symm⟩)⟩
    exact (mul_pos (by simpa [exc] using p) q).trans_eq (excess_top_sup_of_compl on (On.mono o e.2.subset_compl_right)).symm
  choose next h using this
  let q (j : ℕ) : Q := j.rec ⟨(⊥, ∅), by simp⟩ fun _ => next
  exact ⟨_, _, fun j => (q j).2, fun j => h (q j)⟩

variable [v.Pointed]

theorem exists_holds {R : v.Symmetries Φ} (h : R.HasFractions) (e : ∀ φ ∈ s, S.IsCell ((R.scaling φ).app α)) (f : S.bound * α.peak ≤ w) (p : 0 < δ) :
    ∃ B, R.field B ∧ 0 < exc ⊤ B ∧ ∀ φ ∈ s, ∀ g, Holds v δ ((R.scaling φ).scale * w) ((R.scaling φ).app α) (R.act φ (perm g B)) := by
  obtain ⟨X, -, -, x, has, -⟩ := h.exists_scaled e f (half_pos p)
  obtain ⟨N, A, rfl⟩ := X.exists_rep
  obtain ⟨n, a, pos⟩ := Sys.over_sys.1 x
  obtain ⟨C, c, co⟩ := R.rich.exists_isCompl (R.rich.swaps_iff_le_exchangeable.1 R.swaps (R.le n))
  have b : R.field (N ⊓ A ⊔ C) := Class.sup _ (Class.inf _ (R.le n) a) (R.le c)
  have into : Into R.const 0 (sys N A) (sys ⊤ (N ⊓ A ⊔ C)) := by
    simpa using (into_congr (k := R.const) (by rw [inf_comm N (_ ⊔ C), sup_inf_assoc_of_le _ inf_le_left, co.symm.inf_eq_bot, sup_bot_eq])).trans
      (into_of_le le_top (co.sup_eq_top.ge.trans (sup_le_sup_left (le_sup_right (a := N ⊓ A)) _)))
  generalize N ⊓ A ⊔ C = B at b into
  replace pos : 0 < exc ⊤ B := by simpa using into.rank_pos_iff.1 x.pos
  have : ∀ᶠ r in 𝓝 (0 : ℝ), ∀ φ ∈ s, ∃ T ∈ v.frames, (R.scaling φ).scale * w ≤ T.width ∧ r ≤ T.unit * ((R.scaling φ).app α).area ∧
      Into v.const δ (v.pad T ((R.scaling φ).app α)) (R.conj φ (sys N A)) := s.eventually_all.2 fun φ m => by
    obtain ⟨T, t, eq, -, i⟩ := (has φ m 0).into δ (half_lt_self p)
    exact (eventually_le_nhds (mul_pos T.unit_pos (e φ m).pos)).mono fun r l => ⟨T, t, by simp [eq], l, by simpa using i⟩
  obtain ⟨r, r₀, h, r₁⟩ := (this.and (eventually_le_nhds one_pos)).exists_gt
  obtain ⟨V, cV, o, -⟩ := Sys.exists_sites B B
  obtain ⟨Q, q, oQ, rQ⟩ := R.rich.ample.exists_rk cV (sub_nonneg.2 r₁) (sub_le_self _ r₀.le)
  replace rQ : exc ⊤ Q = r := by simp [exc, rQ]
  have eq := rQ ▸ excess_top_sup_of_compl o oQ
  have b' : R.field (B ⊔ Q) := Class.sup _ b (R.le q)
  replace into := into.trans (into_mul R.rich R.swaps _ (Sys.over_sys.2 ⟨Class.top _, R.le q, rQ ▸ r₀⟩))
  rw [sys_mul (Class.top _) o (Class.top _) oQ, top_inf_eq] at into
  refine ⟨_, b', eq ▸ mul_pos pos r₀, fun φ m g => ?_⟩
  obtain ⟨T, t, wide, small, i⟩ := h φ m
  refine ⟨T, t, wide, ?_, ?_⟩
  · grw [excess_top_act _ _ (R.field.perm_mem g b'), ← small, ← mul_le_of_le_one_left r₀.le (excess_le_one₂ ⊤ B), ← eq, ← (perm g).excess_hom_eq ⊤ (B ⊔ Q), Lax.map_top]
  · have := i.trans (R.into_conj φ into x (Sys.over_sys.2 ⟨Class.top _, b', eq ▸ mul_pos pos r₀⟩))
    rw [← sys_perm g, Lax.map_top, R.conj_sys φ (Class.top _) (R.field.perm_mem g b')] at this
    simpa using this

theorem _root_.SteinbergRankThree.Surface.Var.Setting.hasImitations (R : v.Setting Φ) (pads : R.HasPads) (iso : R.HasIsolation) (fr : R.HasFractions) :
    R.HasApproximations := fun s A a t pt ε p => by
  obtain rfl | ne := s.eq_empty_or_nonempty
  · exact .of_forall fun _ _ _ _ => ⟨A, a, 0, by simp⟩
  have mem {X : Ω.Sub Unit} (φ) (x : R.field X) := R.field_le (R.act.mem φ x)
  have cell := s.eventually_all.2 fun φ _ => ((R.scaling φ).tendsto_app_plateau (t := t)).eventually ((plateau_nhdsSet S.nhd_mem).and plateau_ne_zero)
  have le {ψ : Profile G} (e : S.nhd ∈ 𝓝ˢ (tsupport ψ) ∧ ψ ≠ 0) (φ Y) : v.acts ψ Y (R.act φ A) ≤ exc ⊤ A :=
    (v.acts_le_excess ⟨subset_of_mem_nhdsSet e.1, e.2⟩ (mem φ a) (Class.top _) le_top).trans (excess_top_act _ φ a).le
  obtain z | pA := le_or_gt (exc ⊤ A) 0
  · exact cell.mono fun ψ e _ _ _ => ⟨A, a, 0, le_rfl, fun φ m Y _ => by grw [zero_mul, sub_zero, abs_of_nonneg (v.acts_nonneg ..), le (e φ m), z, p]⟩
  obtain ⟨c, pc, reads⟩ := exists_reads R pads iso ne
  obtain ⟨η, pη, l₁, l₂⟩ : ∃ η > 0, η ≤ c / 2 ∧ η ≤ c * ε / 34 := ⟨min (c / 2) (c * ε / 34), by positivity, by simp⟩
  obtain ⟨J, hJ⟩ := exists_lt_nsmul pη (1 + η)
  filter_upwards [cell, reads t pt η pη, plateau_peak] with ψ cell reads peak U cU oA
  obtain ⟨β, low, thin⟩ := (((tendsto_peak_thin (G := G)).eventually_le_const (mul_pos two_pos pt)).and (s.eventually_all.2 fun φ m =>
    (R.scaling φ).tendsto_app_thin.eventually (S.thin_isCell.and (thin_between v (cell φ m).1 (cell φ m).2 (mem φ a) ((R.act φ).on a oA) pη)))).exists
  obtain ⟨B, b, pB, holds⟩ := exists_holds fr (fun φ m => (thin φ m).1) (mul_le_mul_of_nonneg_left low S.bound_pos.le) pη
  obtain ⟨N, W, hN, next⟩ := exists_powers b pB cU
  choose cW dW n oN pN using hN
  have oN' j : On (U ∪ ⋃ j, W j) (N j) := On.inr (On.mono (oN j) (Set.subset_iUnion W j))
  obtain ⟨M, Z, V, cV, d, ⟨x, oM, pM⟩, mono, z, reads⟩ := reads (ι := Fin (2 * J + 1) ⊕ Fin (2 * J + 1)) (Sum.elim (N ·) (A ⊔ N ·))
    (cU.union (Set.countable_iUnion cW)) (Sum.forall.2 ⟨fun j => ⟨n j, oN' j, pN j⟩, fun j => ⟨Class.sup _ a (n j), Class.sup _ (On.inl oA) (oN' j),
      (mul_pos pA (pN j)).trans_eq (excess_top_sup_of_compl oA (On.mono (oN j) (dW j).subset_compl_left)).symm⟩⟩)
  simp only [Set.disjoint_union_left, Set.disjoint_iUnion_left] at d
  simp only [Sum.forall, Fin.forall_iff, Sum.elim_inl, Sum.elim_inr, sup_assoc, Nat.lt_succ_iff] at reads
  choose! D hD near using reads.2
  have xj j : R.field (N j ⊔ M) := Class.sup _ (n j) x
  have oj j : On (W j ∪ V) (N j ⊔ M) := Class.sup _ (On.inl (oN j)) (On.inr oM)
  have dj j := (dW j).union_right d.1
  have pj j : 0 < exc ⊤ (N j ⊔ M) := excess_top_sup_of_compl (oN j) (On.mono oM (d.2 j).subset_compl_left) ▸ mul_pos (pN j) pM
  have rank φ j : exc ⊤ (R.act φ (A ⊔ (N j ⊔ M))) = exc ⊤ A * exc ⊤ (N j ⊔ M) :=
    (excess_top_act _ φ (Class.sup _ a (xj j))).trans (excess_top_sup_of_compl oA (On.mono (oj j) (dj j).subset_compl_left))
  have bounds {j} (l : j ≤ 2 * J) : c * exc ⊤ A / 2 ≤ exc ⊤ (D j) / exc ⊤ (N j ⊔ M) ∧ exc ⊤ (D j) / exc ⊤ (N j ⊔ M) ≤ 1 + η := by
    obtain ⟨φ, m⟩ := ne
    have h := near j l φ m
    have e : S.IsCell _ := ⟨subset_of_mem_nhdsSet (cell φ m).1, (cell φ m).2⟩
    have h₁ := abs_le.1 (h.near (Class.top _))
    have h₂ := h.large
    have h₃ := cut_top_le e (mem φ (Class.sup _ a (xj j))) (monotone_act R.toSymmetries φ mono fun τ => R.le (z τ).1)
    rw [rank] at h₁ h₂ h₃
    rw [excess_top_act _ φ (hD j l)] at h₁
    rw [le_div_iff₀ (pj j), div_le_iff₀ (pj j)]
    have one := mul_le_of_le_one_left (pj j).le (excess_le_one₂ ⊤ A)
    constructor <;> linarith [mul_le_mul_of_nonneg_right l₁ (mul_pos pA (pj j)).le, mul_le_mul_of_nonneg_left one pη.le]
  have step {j φ} (l : j + 1 ≤ 2 * J) (m : φ ∈ s) : ∃ q, ∀ Y, On U Y →
      exc Y (R.act φ (D (j + 1))) / exc ⊤ (N (j + 1) ⊔ M) ≤ q * v.acts ((R.scaling φ).app ψ) Y (R.act φ A) + 8 * η ∧
        q * v.acts ((R.scaling φ).app ψ) Y (R.act φ A) ≤ exc Y (R.act φ (D j)) / exc ⊤ (N j ⊔ M) + 8 * η := by
    obtain ⟨g, eq, oB⟩ := next j
    have b' := R.field.perm_mem g b
    have sup {X X' : Ω.Sub Unit} (x : R.field X) (x' : R.field X') := act_sup R.toSymmetries φ x x'
    replace oB : On (U ∪ (W j ∪ V))ᶜ (perm g B) := On.mono oB fun _ h k =>
      k.elim (Set.disjoint_right.1 (dW _) h.1) fun k => k.elim h.2 (Set.disjoint_left.1 (d.2 _) h.1)
    have same : R.act φ (perm g B) ⊔ R.act φ (N j ⊔ M) = R.act φ (N (j + 1) ⊔ M) := by rw [eq, sup_assoc, sup b' (xj j)]
    have prod : exc ⊤ (N (j + 1) ⊔ M) = exc ⊤ (N j ⊔ M) * exc ⊤ (perm g B) := by rw [eq, sup_assoc, sup_comm, excess_top_sup_of_compl (On.inr (oj j)) oB]
    obtain ⟨_, -, tight⟩ := reads.1 _ l
    obtain ⟨q, h⟩ := (thin φ m).2 (by rw [Scaling.peak_app, peak]; convert holds φ m g using 1; ring)
      ⟨cU.union ((cW j).union cV), dj j, ⟨mem φ b', mem φ (xj j)⟩, ⟨(R.act φ).on b' oB, (R.act φ).on (xj j) (oj j)⟩,
        ⟨monotone_act R.toSymmetries φ mono fun τ => R.le (z τ).1, fun τ => ⟨R.const_le (R.act_const φ (z τ).1), (R.act φ).on (R.le (z τ).1) (On.inr (z τ).2)⟩⟩,
        fun c o e => same ▸ (tight φ m).tight c (On.mono o (Set.compl_subset_compl.2 Set.subset_union_right))
          (by rw [eq, sup b' (n j), ← sup_assoc, e, top_sup_eq])⟩
    refine ⟨q / exc ⊤ (N (j + 1) ⊔ M), fun Y y => ?_⟩
    have close {j} (l : j ≤ 2 * J) := abs_le.1 (((near j l φ m).near (On.inl y)).trans (mul_le_mul_of_nonneg_left
      ((rank φ j).trans_le (mul_le_of_le_one_left (pj j).le (excess_le_one₂ ⊤ A))) pη.le))
    replace h := h Y y
    rw [same, ← sup a (xj _), ← sup a (xj _), excess_top_act _ φ (xj _), excess_top_act _ φ b'] at h
    have p₀ := pj j
    have p₁ := pj (j + 1)
    constructor <;> refine le_of_mul_le_mul_right ?_ p₁ <;> rw [add_mul, div_mul_eq_mul_div q, div_mul_cancel₀ (q * _) p₁.ne']
    · rw [div_mul_cancel₀ _ p₁.ne']; linarith only [h.1, (close l).2]
    · rw [prod] at h ⊢
      rw [← mul_assoc, div_mul_cancel₀ _ p₀.ne']
      linarith only [h.2, mul_le_mul_of_nonneg_right (close (Nat.le_of_succ_le l)).1 (exc_nonneg ⊤ (perm g B))]
  have cA := mul_pos pc pA
  obtain ⟨j, l, drop⟩ := exists_small_drop (x := fun j => exc ⊤ (D j) / exc ⊤ (N j ⊔ M)) (J := J) (η := η) (by
    rw [nsmul_eq_mul] at hJ; linarith only [hJ, (bounds (Nat.zero_le _)).2, (bounds le_rfl).1, cA])
  have big := (bounds (j := j) (by lia)).1
  refine ⟨_, hD (j + 1) (by lia), exc ⊤ A / (exc ⊤ (D j) / exc ⊤ (N j ⊔ M)) / exc ⊤ (N (j + 1) ⊔ M),
    div_nonneg (div_nonneg pA.le (div_nonneg (exc_nonneg ..) (pj _).le)) (pj _).le, fun φ m Y y => ?_⟩
  obtain ⟨q, h⟩ := step (j := j) (by lia) m
  obtain ⟨q', h'⟩ := step (j := j + 1) l m
  have top := (v.acts_const_left ⟨subset_of_mem_nhdsSet (cell φ m).1, (cell φ m).2⟩ (mem φ a) (Class.top _)).trans (excess_top_act _ φ a)
  have h₂ := (h ⊤ (Class.top _)).2
  have h₄ := (h' ⊤ (Class.top _)).1
  rw [top, excess_top_act _ φ (hD _ (by lia))] at h₂ h₄
  rw [div_mul_eq_mul_div, mul_div_assoc]
  exact abs_sub_le (v.acts_nonneg ..) (le (cell φ m) φ Y) pA pc pη.le (by linarith only [l₂]) (by linarith only [big]) (h Y y).1 h₂ (h' Y y).2
    (by linarith only [h₄, drop])

end SteinbergRankThree.FreeModuleBetweenJets
