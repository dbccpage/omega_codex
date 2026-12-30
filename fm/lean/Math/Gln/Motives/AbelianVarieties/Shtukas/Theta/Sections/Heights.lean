import Gln.Motives.AbelianVarieties.Shtukas.Theta.Sections.DependenceOnConditions
import Gln.Motives.AbelianVarieties.Shtukas.Average.Defs
import Gln.Motives.AbelianVarieties.Shtukas.Basic.AlmostAll
import Gln.Motives.AbelianVarieties.Shtukas.Basic.Places
open scoped FiniteCoverTheory.Flags

set_option linter.unusedSectionVars false
noncomputable section
namespace ShtukaTheory.Theta.Sections
open FiniteCoverTheory.Flags hiding dist_sq_eq gap_dil displ_second clip_apply₂ step_eq_top step_eq_bot inf_apply_le_add_apply gap_eq_integral d1_eq_integral len_eq_integral pair_eq_integral pair_indic Steps clamp quadrilateral d1_sq_le dist_sq_le_d1 dist_sq_eq_calls excess_add_add_le pair_supermodular dist_sq_clamp tendsto_truncation excess_map_add_independent_of_capped
open AbelianMotives.Flags Filter Topology MeasureTheory

variable {ℓ : ℕ} [hℓ : Fact ℓ.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {q : ℕ} {η δ : ℝ}
  {W : HeightedPlaceSystem} [HeightAverageLaws] [Steps W] {I : Index} {Y : Coeff W I ℓ} (T : Y.Setup ι) {H : I → ℝ}

def gen (q : ℕ) (θ η : ℝ) (i : I) (P : W.L (Y.Big ι i)) : ℝ := normalisedSectionRank T q θ η i (Y.steps q i) P

def Below (H : I → ℝ) : Prop := ∀ᶠ i in I.𝒰, T.s i * ((∫ v, (T.G i).b v) + 1) * I.U i ≤ H i

variable (Y) in
theorem n_ne : ∀ᶠ i in I.𝒰, Y.n i ≠ 0 :=
  (Steps.large Y (Index.SizeLE.const 2)).mono fun i h e => by norm_num [e] at h

theorem base_pos (i) : 0 < T.s i * ((∫ v, (T.G i).b v) + 1) :=
  mul_pos (T.s_pos i) (add_pos_of_nonneg_of_pos (integral_nonneg (T.G i).nonneg) one_pos)

variable {T}

theorem Below.pos (h : Below T H) : ∀ᶠ i in I.𝒰, 0 < H i := h.mono fun i => (mul_pos (base_pos T i) (I.U_pos i)).trans_le

theorem Below.approx (h : Below T H) (θ : ℝ) (hs : I.HasSize T.s 0) (hq : 0 < q) (hη : 0 ≤ η) (hδ : 0 < δ) :
    ∀ᶠ i in I.𝒰, ∃ S, (∀ P, |normalisedSectionRank T q θ η i S P - gen T q θ η i P| ≤ δ) ∧
      (∀ ω, ∀ Δ > 0, ∀ P, |localSolutionRank T q θ η i ω Δ S P - T.sol q θ η i ω Δ P| ≤ δ) ∧ ∀ P, W.ht P = 0 →
      IsSectionHeightBound W (T.G i) (grid (T.G i) q (T.s i)) (cond W (T.m i) q θ η S P) (unit ℓ ι (Y.n i) (T.s i) * (δ * H i)) := by
  have := width_pos (ι := ι) hq
  have := hℓ.out.pos
  set β := δ / (width ι q * ℓ ^ Fintype.card ι)
  have hβ : 0 < β := by positivity
  have e : (η + 1 / q) * 0 + width ι q * ℓ ^ Fintype.card ι * β = δ := by simp only [β]; field_simp; ring
  have l := (Y.low.mono hs.pos (Index.HasSize.one.div₀ hs).sizeLE).light
  have a := (Finset.range (2 * q ^ 2)).eventually_all.2 fun j _ => Steps.light (q - j / q) (Steps.law Y) l β hβ
  filter_upwards [a, h, n_ne Y, I.eventually_ge (width ι q * (width ι q + ℓ ^ Fintype.card ι) / δ)] with i a h hn u
  simp only [Finset.mem_range] at a
  choose! S d ht using a
  have d' (j hj) := (dist_comm ..).trans_le (d j hj)
  refine ⟨S, fun P => abs_sub_le_iff.2 ⟨?_, ?_⟩, fun ω Δ hΔ P => abs_sub_le_iff.2 ⟨?_, ?_⟩, fun P hP => isSectionHeightBound_of_height_le T hq ht hP ?_⟩
  on_goal 5 => have := base_pos T i; grw [(div_le_iff₀ hδ).1 u, ← h]; exact le_of_eq (by ring)
  all_goals rw [sub_le_iff_le_add', ← e]
  · exact normalisedSectionRank_le_add T hn hq hη le_rfl hβ.le (GaussianFoundations.excess_self₃ _).le fun j hj => (gap_le_dist' ..).trans (d j hj)
  · exact normalisedSectionRank_le_add T hn hq hη le_rfl hβ.le (GaussianFoundations.excess_self₃ _).le fun j hj => (gap_le_dist' ..).trans (d' j hj)
  · exact localSolutionRank_le_add T hn hq hη hΔ le_rfl hβ.le (by simp [meet_self]) fun j hj => (sub_meet_le ..).trans (d j hj)
  · exact localSolutionRank_le_add T hn hq hη hΔ le_rfl hβ.le (by simp [meet_self]) fun j hj => (sub_meet_le ..).trans (d' j hj)

theorem nearly_pos (w : I → Weight) : ∀ᶠ ω in I.nearly fun i => W.weighted (w i), ∀ᶠ i in I.𝒰, 0 < (w i).d (W.pri (ω i)) :=
  Index.nearly_of_ae (p := fun i ω => 0 < (w i).d (W.pri ω)) <| .of_forall fun i =>
    (W.ae_weighted (w i)).mono fun _ => ((w i).nonneg _).lt_of_ne'

theorem Below.liouville (h : Below T H) (θ : ℝ) (hs : I.HasSize T.s 0) (hq : 0 < q) (hη : 0 ≤ η) (hδ : 0 < δ)
    (w : I → Weight) (P : ∀ i, W.L (Y.Big ι i)) (hP : ∀ i, W.ht (P i) = 0) :
    ∀ᶠ ω in I.nearly fun i => W.weighted (w i), ∀ᶠ i in I.𝒰,
      T.sol q θ η i (ω i) (H i * (w i).d (W.pri (ω i))) (P i) ≤ gen T q θ η i (P i) + δ := by
  refine (Index.nearly_eventually_iff_le
    (p := fun i ω => T.sol q θ η i ω (H i * (w i).d (W.pri ω)) (P i) ≤ gen T q θ η i (P i) + δ)).2 fun ε hε => ?_
  have m₁ := min_le_left (δ / 3) (ε * (δ / 3))
  filter_upwards [h.pos, h.approx θ hs hq hη (by positivity : 0 < min (δ / 3) (ε * (δ / 3)))] with i hH ⟨S, a, b, c⟩
  have u := upos T i
  refine (measure_mono_ae ?_).trans (((T.K i).liouville (w i) (ok T i hq) (c _ (hP i)) hH
    (by positivity : 0 < unit ℓ ι (Y.n i) (T.s i) * (δ / 3))).trans (ENNReal.ofReal_le_ofReal ?_))
  · filter_upwards [W.ae_weighted (w i)] with ω d k
    refine lt_of_not_ge fun le => k ?_
    have : localSolutionRank T q θ η i ω _ S (P i) ≤ normalisedSectionRank T q θ η i S (P i) + _ := div_le_add u le
    linarith [abs_le.1 (a (P i)), abs_le.1 (b ω _ (mul_pos hH (((w i).nonneg _).lt_of_ne' d)) (P i))]
  · grw [min_le_right]; exact le_of_eq (by field_simp)

theorem Below.average (h : Below T H) (θ : ℝ) (hs : I.HasSize T.s 0) (hq : 0 < q) (hη : 0 ≤ η) (hδ : 0 < δ)
    {w : I → Weight} {X : ∀ i, AlgebraicPrime → W.L (Y.Big ι i)} {a τ : ℝ} (ha : 0 < a) (ha' : a < 1) (marks : ∀ i, (w i).Marks (X i))
    (hl : ∀ᶠ i in I.𝒰, ∀ v, (w i).d v ≠ 0 → GaussianFoundations.rk (X i v) ≤ τ)
    (hX : ∀ᶠ ω in I.nearly fun i => W.weighted (w i), ∀ᶠ i in I.𝒰, T.sol q θ η i (ω i) (H i * (w i).d (W.pri (ω i))) ⊤ ≤
      T.sol q θ η i (ω i) (H i * (w i).d (W.pri (ω i))) (X i (W.pri (ω i))) + δ) :
    ∀ᶠ i in I.𝒰, ∃ Q, GaussianFoundations.rk Q ≤ (τ + a) / (1 - a) ∧ W.ht Q ≤ .ofReal (4 * H i) ∧ gen T q θ η i ⊤ ≤ gen T q θ η i Q + 26 * (δ / a) := by
  classical
  have wp := width_pos (ι := ι) hq
  have bad := (Index.nearly_eventually_iff_le (p := fun i ω => T.sol q θ η i ω (H i * (w i).d (W.pri ω)) ⊤ ≤
    T.sol q θ η i ω (H i * (w i).d (W.pri ω)) (X i (W.pri ω)) + δ)).1 hX (δ / width ι q) (by positivity)
  filter_upwards [h.pos, h.approx θ hs hq hη hδ, bad, hl, n_ne Y] with i hH ⟨S, A, B, C⟩ bad hl hn
  have u := upos T i
  choose f fin near using fun P => (W.ht_dense (Y.Big ι i)).exists_dist_lt P (by positivity : 0 < min a (δ / (η + 1 / q)))
  obtain ⟨Q, l, ht, le⟩ := (T.K i).average (q := τ + a) (t := 1 - a) (δ := unit ℓ ι (Y.n i) (T.s i) * (4 * δ))
    (ε := δ / width ι q) (w i) (cond W (T.m i) q θ η S) (fun v => if (w i).d v = 0 then ⊥ else f (X i v)) (ok T i hq)
    (fun a j => (em' (InValue q θ η a j)).imp (fun k _ => cond_other k _ _) fun k => ⟨_, fun _ => cond_value k⟩)
    (C _ (W.ht_top _)) hH (by positivity) (by positivity) (by linarith) (by linarith)
    (by
      obtain ⟨K, k⟩ := marks i
      obtain ⟨K', k'⟩ := (w i).simple.loc
      refine ⟨K ⊓ K', fun g hg v => ?_⟩
      simp only [k' g hg.2]
      split_ifs with z
      exacts [rfl, by rw [k g hg.1 v z]])
    (fun v z => by
      simp only [z, ↓reduceIte]
      exact ⟨by linarith [hl v z, FiniteCoverTheory.Flags.rank_sub_rank_le_excess (f (X i v)) (X i v), gap_le_dist' (f (X i v)) (X i v),
        dist_comm (f (X i v)) (X i v), (lt_min_iff.1 (near (X i v))).1], fin _⟩)
    (by
      refine (measure_mono_ae ?_).trans bad
      filter_upwards [W.ae_weighted (w i)] with ω d k le
      have hΔ := mul_pos hH (((w i).nonneg _).lt_of_ne' d)
      have k := div_lt_div_of_pos_right (show _ < _ from k) u
      simp only [d, ↓reduceIte] at k
      rw [add_div, mul_div_cancel_left₀ _ u.ne'] at k
      change localSolutionRank T q θ η i ω _ S _ + _ < localSolutionRank T q θ η i ω _ S ⊤ at k
      have := localSolutionRank_le_add T (θ := θ) (S := S) (S' := S) hn hq hη hΔ (by positivity) le_rfl
        ((sub_meet_le ω _ _ _).trans (lt_min_iff.1 (near (X i (W.pri ω)))).2.le) fun j _ => by simp [meet_self]
      rw [mul_div_cancel₀ _ (by positivity)] at this
      linarith [abs_le.1 (B ω _ hΔ ⊤), abs_le.1 (B ω _ hΔ (X i (W.pri ω)))])
  refine ⟨Q, l, ht, ?_⟩
  have : normalisedSectionRank T q θ η i S ⊤ ≤ normalisedSectionRank T q θ η i S Q + 24 * (δ / a) :=
    div_le_add u (le.trans_eq (by rw [grid_rank (D_pos T i), sub_sub_cancel]; field_simp; ring))
  linarith [abs_le.1 (A ⊤), abs_le.1 (A Q), le_div_self hδ.le ha ha'.le]

end ShtukaTheory.Theta.Sections
