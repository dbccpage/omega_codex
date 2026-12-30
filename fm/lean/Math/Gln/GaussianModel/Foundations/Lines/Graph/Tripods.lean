import Gln.GaussianModel.Foundations.Lines.Graph.Plane

set_option linter.unusedSectionVars false
noncomputable section
namespace GaussianFoundations.Lines
open Filter Topology ENNReal MeasureTheory Set
variable {Λ L : Type} [CompleteLattice L] [Legs Λ L] {S U : Set Λ} {i j k : Λ} {X Y Z M : L} {u v D D' : ℝ → L} {a b c s t w δ κ q : ℝ}
  {E F : Type} [MetricSpace E] [ProperSpace E] [MeasurableSpace E] [BorelSpace E]
  [MetricSpace F] [ProperSpace F] [MeasurableSpace F] [BorelSpace F]

def homPart {α : Type*} [CompleteLattice α] (R X : ℝ → α) (M : α) : α :=
  ⨅ n : ℕ, ⨆ k : ℕ, M ⊓ (R ((k + 1) / 2 ^ n) ⊓ X (k / 2 ^ n))

@[simps toGraded m] def Graded.tripod (A : Graded L i) (m : ℝ → L) (f : IsFlag m) (l : ∀ c, Lies {i} (m c))
    (h : ∀ s c, 0 ≤ s → 0 < c → IsCompl (A.deg (s + c) ⊓ A.x s) (m c)) : Tripod L i := ⟨A, m, f, l, fun t a c p q => by
  have := A.unit_pos
  rcases q.eq_or_lt with rfl | q
  · simp [f.top, A.rank_piece t p]
  rcases le_total t (a + c) with n | n
  · rw [((h a c p q).1.mono_left (inf_le_inf_right _ (A.mono n))).eq_bot, rank_bot, ofReal_of_nonpos (by nlinarith)]
  have e := excess_add_rank_inf {i} (A.deg t ⊓ A.x a) (m c)
  rw [← excess_sup_self {i}, ((h a c p q).2.mono_left (inf_le_inf_right _ (A.mono n))).eq_top, corank_of_isCompl {i} (h a c p q),
    A.rank_piece _ p, A.rank_piece _ p, add_sub_cancel_left] at e
  rw [mul_sub, ofReal_sub _ (by positivity), ← e, ENNReal.add_sub_cancel_left ofReal_ne_top]⟩

namespace Tripod
variable (T : Tripod L i) (T' : Tripod L j)

theorem rank_inf_le (t s c) : rank {i} (T.deg t ⊓ T.x s ⊓ T.m c) ≤ .ofReal T.unit * .ofReal (t - s - c) := by
  rw [← T.flag_x.max_zero, ← T.flag_m.max_zero, T.rank_eq t (le_max_right s 0) (le_max_right c 0), ofReal_mul T.unit_pos.le]
  gcongr <;> simp
theorem disjoint_piece (l : t - s ≤ c) : Disjoint (T.deg t ⊓ T.x s) (T.m c) :=
  disjoint_iff.2 ((rank_eq_zero {i}).1 (by simpa [ofReal_of_nonpos (sub_nonpos.2 l)] using T.rank_inf_le t s c))
theorem isCompl_piece (p : 0 ≤ s) (c) : IsCompl (T.deg (s + c) ⊓ T.x s) (T.m c) := by
  have d := T.disjoint_piece (add_sub_cancel_left s c).le
  refine ⟨d, codisjoint_iff_le_sup.2 (T.union ▸ iSup_le fun t => (T.mono (le_max_left t (s + c))).trans ?_)⟩
  rcases le_total c 0 with q | q
  · simp [T.flag_m.top q]
  have l := le_max_right t (s + c)
  generalize max t (s + c) = t at l
  refine (eq_of_rank_le {i} (X := T.deg (s + c) ⊓ T.x s ⊔ T.deg t ⊓ T.m c) (sup_le (inf_le_of_left_le (T.mono l)) inf_le_left) ?_).ge.trans
    (sup_le_sup_left inf_le_right _)
  rw [rank_sup_of_disjoint {i} (d.mono_right (inf_le_right : T.deg t ⊓ T.m c ≤ _)), T.rank_deg, T.rank_piece _ p,
    show rank {i} (T.deg t ⊓ T.m c) = .ofReal (T.unit * _) from T.flip.rank_piece t q]
  exact le_trans (ofReal_le_ofReal (by linarith)) ofReal_add_le
theorem isCompl_m (c) : IsCompl (T.deg c) (T.m c) := T.flip.isCompl c
theorem corank_m (c) : excess {i} ⊤ (T.m c) = .ofReal (T.unit * c) := T.flip.corank_x c

theorem disjoint_m {G : Grading L S E} {H : Grading L U F} {f g} (m : G.Maps f T.grading) (n : G.Maps g H) {V : Set E}
    (l : ∀ p ∈ V, ∀ q ∈ V, g p = g q → f p - f q ≤ δ) (hV : MeasurableSet V := by borel) (d : i ∉ U := by legs) :
    Disjoint (G V) (T.m δ) := by
  have key {K} (k : K ⊆ V) (c : IsCompact K) {ε} (p : 0 < ε) : G K ⊓ T.m (δ + ε) = ⊥ := by
    by_contra e
    obtain ⟨y, hy⟩ := H.terms_nonempty.2 e
    obtain ⟨s, hs⟩ : ∃ s, ∀ x ∈ K, g x = y → f x ∈ Ioo s (s + (δ + ε)) := by
      rcases (K ∩ g ⁻¹' {y}).eq_empty_or_nonempty with e | e
      · exact ⟨0, fun x a b => (e.subset ⟨a, b⟩).elim⟩
      obtain ⟨z, a, b⟩ := (c.inter_right (isClosed_singleton.preimage n.1)).exists_isMinOn e m.1.continuousOn
      exact ⟨f z - ε / 2, fun x u v => ⟨by linarith [isMinOn_iff.1 b x ⟨u, v⟩], by linarith [l x (k u) z (k a.1) (v.trans a.2.symm)]⟩⟩
    have o := ((c.diff ((isOpen_Ioo (a := s) (b := s + (δ + ε))).preimage m.1)).image n.1).isClosed
    have r := ((G.respects_part g K n.1.measurable).inf (n.respects_of_lies (T.m (δ + ε)))) o.measurableSet
    obtain ⟨x, a, b⟩ := (H.terms_subset_iff o).2 (r.le.trans (sup_le (inf_le_right.trans (n.2 o.measurableSet).le) (by
      rw [inf_right_comm, ← G.inter _ _ r.1.compl]
      refine ((T.disjoint_piece (add_sub_cancel_left s (δ + ε)).le).mono_left ?_).le_bot.trans bot_le
      rw [← T.grading_Ioo, m.eq _]
      exact G.mono fun x a => by_contra fun b => a.2 ⟨x, ⟨a.1, b⟩, rfl⟩))) hy
    exact a.2 (hs x a.1 b)
  refine .mono_right (T.flag_m.le_of_forall_gt (fun _ => T.corank_m _) fun ε p => le_iSup (fun ε : Ioi (0 : ℝ) => T.m (δ + ε)) ⟨ε, p⟩) ?_
  rw [disjoint_iff, inf_iSup_directed _ (Antitone.directed_le fun a b l => T.flag_m.anti (by simpa)), iSup_eq_bot, G.eq_iSup_compact V]
  intro ε
  simp only [iSup_and', iSup_subtype']
  rw [inf_comm, inf_iSup_directed, iSup_eq_bot]
  · exact fun K => (inf_comm _ _).trans (key K.2.1 K.2.2 ε.2)
  · exact fun a b => ⟨⟨a.1 ∪ b.1, union_subset a.2.1 b.2.1, a.2.2.union b.2.2⟩, G.mono subset_union_left, G.mono subset_union_right⟩
theorem disjoint_fst (B : Graded L j) (h : i ≠ j) {V : Set (ℝ × ℝ)} (l : ∀ a a' b, (a, b) ∈ V → (a', b) ∈ V → a - a' ≤ δ)
    (hV : MeasurableSet V := by borel) : Disjoint (T.plane B h V) (T.m δ) :=
  T.disjoint_m (T.plane_fst B h) (T.plane_snd B h) (fun p a q b e => l p.1 q.1 p.2 a (e ▸ b)) hV
theorem disjoint_snd (A : Graded L i) (h : i ≠ j) {V : Set (ℝ × ℝ)} (l : ∀ a b b', (a, b) ∈ V → (a, b') ∈ V → b - b' ≤ δ)
    (hV : MeasurableSet V := by borel) : Disjoint (A.plane T'.1 h V) (T'.m δ) :=
  T'.disjoint_m (A.plane_snd T'.1 h) (A.plane_fst T'.1 h) (fun p a q b e => l p.1 p.2 q.2 a (e ▸ b)) hV
theorem disjoint_strip_fst (B : Graded L j) (h : i ≠ j) (l : t - s ≤ δ) : Disjoint (T.strip B s t) (T.m δ) :=
  T.plane_strip B h s t ▸ T.disjoint_fst B h (by grind)
theorem disjoint_strip_snd (A : Graded L i) (h : i ≠ j) (l : t - s ≤ δ) : Disjoint (A.strip T'.1 s t) (T'.m δ) :=
  A.plane_strip T'.1 h s t ▸ T'.disjoint_snd A h (by grind)
theorem disjoint_sup (h : i ≠ j) {V : Set (ℝ × ℝ)} (l : ∀ a a' b, (a, b) ∈ V → (a', b) ∈ V → a - a' ≤ δ)
    (m : ∀ p ∈ V, s ≤ p.2 ∧ p.2 ≤ s + c) (hV : MeasurableSet V := by borel) : Disjoint (T.plane T'.1 h V) (T.m δ ⊔ T'.m c) := by
  have k : T.plane T'.1 h V ≤ T'.deg (s + c) ⊓ T'.x s := by
    rw [← T'.grading_Icc, (T.plane_snd T'.1 h).eq _]
    exact Grading.mono _ m
  refine fun Y a b => T.disjoint_fst T'.1 h l hV a ((le_inf (a.trans k) b).trans ?_)
  rw [sup_comm, Exact.inf_mixed {j}, (T'.disjoint_piece (by simp)).eq_bot]
  simp

theorem excess_m (hX : Lies S X) (d : Disjoint S {j}) : excess (S ∪ {j}) X (T'.m δ) = rank S X * .ofReal (T'.unit * δ) := by
  simpa [corank_m] using excess_mul S {j} (X := X) (Y := ⊥) (V := ⊤) (W := T'.m δ) d rfl
theorem rank_le_of_disjoint (hX : Lies S X) (d : Disjoint S {j}) (hY : Lies (S ∪ {j}) Y) (l : Disjoint Y (T'.m δ)) (m : Y ≤ X ⊔ T'.m δ) :
    rank (S ∪ {j}) Y ≤ rank S X * .ofReal (T'.unit * δ) := by
  rw [← T'.excess_m hX d, ← excess_sup_self (S ∪ {j}) (X := X), ← excess_of_disjoint (S ∪ {j}) l]
  exact excess_mono _ m le_rfl
theorem rank_le_of_strip (A : Graded L i) (h : i ≠ j) (l : Y ≤ A.strip T'.1 s (s + δ)) (m : Y ≤ X ⊔ T'.m δ)
    (hX : Lies {i} X := by legs) (hY : Lies {i, j} Y := by legs) : rank {i, j} Y ≤ rank {i} X * .ofReal (T'.unit * δ) :=
  T'.rank_le_of_disjoint hX (disjoint_singleton.2 h) hY ((T'.disjoint_strip_snd A h (by simp)).mono_left l) m
theorem deg_le_parallelogram (A : Graded L i) (h : i ≠ j) (l : w ≤ s) (δ) : A.deg w ≤ A.deg w ⊓ A.strip T'.1 s (s + δ) ⊔ T'.m δ := by
  rcases le_total w 0 with p | p
  · simp [A.deg_eq_bot p]
  rcases le_total δ 0 with q | q
  · simp [T'.flag_m.top q]
  have e := excess_split' {i, j} (T'.m δ) (inf_le_left : A.deg w ⊓ A.strip T'.1 s (s + δ) ≤ _)
  have := A.finRank_total T'.1 (s + δ) h
  rw [excess_of_disjoint {i, j} ((T'.disjoint_strip_snd A h (add_sub_cancel_left s δ).le).inf_left' (A.deg w)), ← ofReal_rk {i, j} _,
    A.rk_deg_strip T'.1 h p l (by simpa), show excess {i, j} (A.deg w) (T'.m δ) = rank {i} (A.deg w) * _ from T'.excess_m (S := {i}) (A.lies_deg w) (disjoint_singleton.2 h),
    A.rank_deg, ← ofReal_mul (mul_nonneg A.unit_pos.le p), add_sub_cancel_left, mul_mul_mul_comm] at e
  exact (excess_eq_zero {i, j}).1 ((ENNReal.add_left_inj ofReal_ne_top).1 (e.symm.trans (zero_add _).symm))

theorem eq_bot_of_respects {G : Grading L S E} {d : Disjoint S {j}} (f : E → ℝ) (r : (G.prod T'.grading d).Respects (fun p => f p.1 + p.2) Y)
    (hY : Lies (S ∪ {j}) Y) (C : ℝ≥0∞) (hC : C ≠ ∞) (l : ∀ δ > 0, ∃ X, Lies S X ∧ rank S X ≤ C * .ofReal δ ∧ Y ≤ X ⊔ T'.m δ) : Y = ⊥ := by
  obtain ⟨W, hW⟩ : ∃ W : ℝ → ℝ → L, ∀ s t, W s t = Y ⊓ G.prod T'.grading d ((fun p => f p.1 + p.2) ⁻¹' Ico s t) := ⟨_, fun _ _ => rfl⟩
  have lies s t : Lies (S ∪ {j}) (W s t) := by rw [hW]; legs
  have one s δ (p : 0 < δ) : rank (S ∪ {j}) (W s (s + δ)) ≤ C * .ofReal δ * .ofReal (T'.unit * δ) := by
    obtain ⟨X, hX, a, b⟩ := l δ p
    refine (T'.rank_le_of_disjoint (δ := δ) hX d (lies _ _) ?_ (hW _ _ ▸ inf_le_of_left_le b)).trans (by gcongr)
    rw [hW]
    exact (T'.disjoint_m Grading.maps_snd Grading.maps_fst (by grind) (r measurableSet_Ico).1 (by simpa using d)).inf_left' Y
  have many s δ (p : 0 < δ) (n : ℕ) : rank (S ∪ {j}) (W s (s + n * δ)) ≤ C * .ofReal δ * .ofReal (T'.unit * δ) * n := by
    induction n with
    | zero => simp [hW]
    | succ n ih =>
      push_cast
      rw [hW, add_one_mul, ← add_assoc, ← Ico_union_Ico_eq_Ico (b := s + n * δ) (le_add_of_nonneg_right (by positivity)) (by linarith),
        preimage_union, (r measurableSet_Ico).inf_union, ← hW, ← hW, mul_add_one]
      exact (excess_sup_le _ _ _ _).trans (add_le_add ih (one _ δ p))
  have zero s : W s (s + 1) = ⊥ := by
    have z := ENNReal.Tendsto.mul_const (b := .ofReal T'.unit)
      (ENNReal.Tendsto.const_mul (tendsto_ofReal tendsto_inv_atTop_nhds_zero_nat) (.inr hC)) (.inr ofReal_ne_top)
    simp only [ofReal_zero, mul_zero, zero_mul] at z
    refine (rank_eq_zero _ (lies _ _)).1 (le_zero_iff.1 (ge_of_tendsto z ((eventually_gt_atTop 0).mono fun n p => ?_)))
    have := many s (n : ℝ)⁻¹ (by positivity) n
    rwa [mul_assoc, ← ofReal_natCast, ← ofReal_mul' n.cast_nonneg, inv_mul_cancel_right₀ (by positivity), mul_inv_cancel₀ (by positivity)] at this
  have := Grading.Splits.inf_iUnion fun n : ℤ => r (measurableSet_Ico (a := (n : ℝ)) (b := n + 1))
  simpa only [← hW, zero, ← preimage_iUnion, iUnion_Ico_intCast, preimage_univ, Grading.univ, inf_top_eq, iSup_bot] using this

theorem disjoint_of_hom (h : i ≠ j) (a : T.Hom T'.1 Y) (m : ∀ δ > 0, Y ≤ T.m (c - δ) ⊔ T'.m δ) (l : t - s ≤ c)
    (hY : Lies {i, j} Y := by legs) : Disjoint (T.deg t ⊓ T.x s) Y := by
  refine disjoint_iff.2 (T'.eq_bot_of_respects (G := T.grading) (d := disjoint_singleton.2 h) id ((T.hom_iff T'.1 h).1
    (T.hom_inf _ h (T.hom_inf _ h (T.hom_deg _ h t) (T.hom_x _ h s)) a)) (show Lies {i, j} _ by legs) (.ofReal T.unit) ofReal_ne_top
    fun δ p => ⟨_, by legs, (T.rank_inf_le t s (c - δ)).trans (by gcongr; linarith), ?_⟩)
  grw [m δ p, Exact.inf_mixed {i}]
  exact sup_le_sup_left inf_le_right _

theorem maps_rescale (hq : 0 < q) : T.grading.Maps (· * q) (T.rescale q hq).grading := by
  refine Grading.maps_of_nhds _ _ (by fun_prop) fun p u m => ?_
  obtain ⟨a, b, _, m, l⟩ := exists_Icc_mem_subset_of_mem_nhds m
  exact ⟨_, (continuous_mul_const q).continuousAt.preimage_mem_nhds m, le_trans (by simp [preimage_mul_const_Icc₀ a b hq]) (Grading.mono _ l)⟩
theorem maps_rescale_fst (B : Graded L j) (h : i ≠ j) (hq : 0 < q) :
    (T.plane B h).Maps (fun p => (p.1 * q, p.2)) ((T.rescale q hq).plane B h) :=
  ((T.plane_fst B h).trans (T.maps_rescale hq)).prod (T.plane_snd B h) _
theorem maps_rescale_snd (A : Graded L i) (h : i ≠ j) (hq : 0 < q) :
    (A.plane T'.1 h).Maps (fun p => (p.1, p.2 * q)) (A.plane (T'.rescale q hq).1 h) :=
  (A.plane_fst T'.1 h).prod ((A.plane_snd T'.1 h).trans (T'.maps_rescale hq)) _

end Tripod
end GaussianFoundations.Lines
