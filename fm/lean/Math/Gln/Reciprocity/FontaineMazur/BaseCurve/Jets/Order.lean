import Gln.Reciprocity.FontaineMazur.BaseCurve.Jets.LimitDimensions

noncomputable section

open Filter Topology Real MeasureTheory MetricLattice CatZeroCone EuclideanCone FontaineMazurTheory.Weil
open scoped NNReal RealInnerProductSpace

namespace FontaineMazurTheory.FirstCurve

theorem smul_block_le {s s' a b a' b' : ℝ} (h : 0 ≤ s) (hs : s ≤ s') (ha : a' ≤ a) (hb : b ≤ b') :
    s • block a b ≤ s' • block a' b' :=
  smul_le_smul hs (block_mono ha hb) h (Set.indicator_nonneg fun _ _ => zero_le_one)

theorem smul_block_apply (s a b u : ℝ) : (s • block a b) u = if a < u ∧ u ≤ b then s else 0 := by
  simp [block, Set.indicator_apply]

namespace Span

variable {Λ : DepthSpace} {G : Ground Λ} {P : PrimeDepths Λ} {S : Stairs G.toBundle P} (T : Span S)

structure HasStep (N : ℕ → G.Sub) (D : ℝ → ℝ) : Prop where
  isStep : IsStep D
  nonneg : 0 ≤ D
  holds : ∃ M, T.Holds M D ∧ T.AsymptoticallyLEInSpan M N

def Ord (N : ℕ → G.Sub) (u s : ℝ) : Prop := ∃ a < u, ∃ b > u, T.HasStep N (s • block a b)

def Has (N : ℕ → G.Sub) (D : ℝ → ℝ) : Prop := ∀ᵐ u, ∀ s > 0, s < D u → T.Ord N u s

variable {T} {M N N' : ℕ → G.Sub} {D D' : ℝ → ℝ} {u s s' a b a' b' : ℝ}

theorem hasStep_zero (N : ℕ → G.Sub) : T.HasStep N 0 := ⟨.zero, le_rfl, N, T.holds_zero N, T.le_of_le le_rfl⟩

theorem HasStep.sup (h : T.HasStep N D) (h' : T.HasStep N D') : T.HasStep N (D ⊔ D') := by
  obtain ⟨st, pos, M, hM, le⟩ := h
  obtain ⟨st', pos', M', hM', le'⟩ := h'
  exact ⟨st.sup st', le_sup_of_le_left pos, _, T.holds_sup pos pos'
    (T.holds_mono (T.holds_inf pos (T.holds_span pos) hM) le_sup_left pos le_rfl)
    (T.holds_mono (T.holds_inf pos' (T.holds_span pos') hM') le_sup_right pos' le_rfl), le.sup le'⟩

theorem HasStep.shrink (h : T.HasStep N (s • block a b)) (pos : 0 ≤ s') (hs : s' ≤ s) (ha : a ≤ a') (hb : b' ≤ b) :
    T.HasStep N (s' • block a' b') :=
  ⟨(IsStep.block ..).smul _, smul_block_nonneg pos _ _, h.holds.imp fun _ h =>
    ⟨T.holds_mono h.1 le_rfl (smul_block_nonneg pos _ _) (smul_block_le pos hs ha hb), h.2⟩⟩

theorem ord_of_holds (h : T.Holds M (s • block a b)) (pos : 0 ≤ s) (ha : a < u) (hb : u < b) : T.Ord M u s :=
  ⟨a, ha, b, hb, (IsStep.block ..).smul _, smul_block_nonneg pos _ _, M, h, T.le_of_le le_rfl⟩

theorem Ord.of_le (h : T.Ord N u s) (le : T.AsymptoticallyLEInSpan N N') : T.Ord N' u s := by
  obtain ⟨a, ha, b, hb, st, pos, M, hM, h⟩ := h
  exact ⟨a, ha, b, hb, st, pos, M, hM, h.trans le⟩

theorem Ord.inf (h : T.Ord N u s) (h' : T.Ord N' u s) (pos : 0 ≤ s) : T.Ord (N ⊓ N') u s := by
  obtain ⟨a, ha, b, hb, h⟩ := h
  obtain ⟨a', ha', b', hb', h'⟩ := h'
  obtain ⟨st, p, M, hM, le⟩ := h.shrink pos le_rfl (le_max_left a a') (min_le_left b b')
  obtain ⟨_, _, M', hM', le'⟩ := h'.shrink pos le_rfl (le_max_right a a') (min_le_right b b')
  exact ⟨_, max_lt ha ha', _, lt_min hb hb', st, p, _, T.holds_inf p hM hM',
    ((T.le_of_le inf_le_left).trans le).inf ((T.le_of_le inf_le_right).trans le')⟩

theorem has_zero (N : ℕ → G.Sub) : T.Has N 0 := .of_forall fun _ _ h h' => (lt_asymm h h').elim

theorem has_block (h : ∀ u, a < u → u < b → ∀ r > 0, r < s → T.Ord N u r) : T.Has N (s • block a b) := by
  filter_upwards [Measure.ae_ne volume b] with u ne r pos lt
  rw [smul_block_apply] at lt
  split_ifs at lt with hu
  exacts [h u hu.1 (hu.2.lt_of_ne ne) r pos lt, (lt_asymm pos lt).elim]

namespace Has

theorem of_le (h : T.Has N D) (le : T.AsymptoticallyLEInSpan N N') : T.Has N' D :=
  Eventually.mono h fun _ h s pos lt => (h s pos lt).of_le le

theorem anti (h : T.Has N D) (le : D' ≤ D) : T.Has N D' :=
  Eventually.mono h fun u h s pos lt => h s pos (lt.trans_le (le u))

theorem inf (h : T.Has N D) (h' : T.Has N' D) : T.Has (N ⊓ N') D :=
  (Eventually.and h h').mono fun _ h s pos lt => (h.1 s pos lt).inf (h.2 s pos lt) pos.le

theorem sup (h : T.Has N D) (h' : T.Has N' D') : T.Has (N ⊔ N') (D ⊔ D') :=
  (Eventually.and h h').mono fun _ h s pos lt => (lt_max_iff.1 lt).elim
    (fun lt => (h.1 s pos lt).of_le (T.le_of_le le_sup_left)) fun lt => (h.2 s pos lt).of_le (T.le_of_le le_sup_right)

theorem add (h : T.Has N D) (h' : T.Has N' D') (apart : ∀ u, D u = 0 ∨ D' u = 0) : T.Has (N ⊔ N') (D + D') :=
  (h.sup h').anti fun u => by rcases apart u with e | e <;> simp [e]

theorem top_le (h : T.Has N D) (hD : Integrable D) (nonneg : 0 ≤ D) (lt : 1 < deg D) : T.AsymptoticallyLEInSpan ⊤ N := by
  classical
  by_contra no
  have small : ∀ {D}, T.HasStep N D → ∫⁻ u, ENNReal.ofReal (D u) ≤ 1 := by
    rintro D ⟨st, pos, M, hM, le⟩
    rw [← ofReal_integral_eq_lintegral_ofReal st.regular.integrable (.of_forall pos), ENNReal.ofReal_le_one]
    exact not_lt.1 fun lt => no ((T.top_le_of_tendsto (T.bezout hM st pos lt)).trans le)
  obtain ⟨e, onto⟩ := exists_surjective_nat (ℚ × ℚ × ℚ)
  let box : ℕ → ℝ → ℝ := fun k => ((e k).1 : ℝ) • block (e k).2.1 (e k).2.2
  let f : ℕ → ℝ → ℝ := fun k => if T.HasStep N (box k) then box k else 0
  have hf : ∀ k, T.HasStep N (f k) := fun k => by
    dsimp only [f]; split_ifs with h; exacts [h, hasStep_zero N]
  have hg : ∀ k, T.HasStep N (partialSups f k) := fun k => by
    rw [partialSups_apply]; exact Finset.sup'_induction _ _ (fun _ h _ h' => h.sup h') fun k _ => hf k
  have cover : ∀ᵐ u, ENNReal.ofReal (D u) ≤ ⨆ k, ENNReal.ofReal (partialSups f k u) := by
    filter_upwards [h] with u h
    refine ENNReal.le_of_forall_nnreal_lt fun r hr => ?_
    obtain ⟨s, rs, lt⟩ := exists_rat_btwn (ENNReal.coe_lt_ofReal.1 hr)
    have pos := r.2.trans_lt rs
    obtain ⟨a, ha, b, hb, h⟩ := h s pos lt
    obtain ⟨a', ha, ha'⟩ := exists_rat_btwn ha
    obtain ⟨b', hb', hb⟩ := exists_rat_btwn hb
    obtain ⟨k, hk⟩ := onto (s, a', b')
    refine le_iSup_of_le k (ENNReal.ofReal_coe_nnreal.ge.trans (ENNReal.ofReal_le_ofReal ?_))
    refine le_trans ?_ (le_partialSups f k u)
    simp only [f, box, hk, h.shrink pos.le le_rfl ha.le hb.le, if_true, smul_block_apply, ha', hb'.le, and_self, rs.le]
  have := lintegral_mono_ae cover
  rw [lintegral_iSup' (fun k => (hg k).isStep.regular.integrable.aemeasurable.ennreal_ofReal)
    (.of_forall fun u _ _ h => ENNReal.ofReal_le_ofReal ((partialSups f).monotone h u)),
    ← ofReal_integral_eq_lintegral_ofReal hD (.of_forall nonneg)] at this
  exact lt.not_ge (ENNReal.ofReal_le_one.1 (this.trans (iSup_le fun k => small (hg k))))

end Has

end Span

end FontaineMazurTheory.FirstCurve
