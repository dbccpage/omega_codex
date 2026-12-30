import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Lengths.DepthFiltration
import Gln.GaussianModel.Foundations.Nullstellensatz.DeFinetti.HahnBanachMeasures
noncomputable section
namespace FormsAsCovers.Summit.Prime.Banded
open GaussianFoundations GaussianFoundations.Laurent FormsAsCovers.Tuples Residues Lin.Sub MeasureTheory Filter Topology Finset
open GaussianFoundations.TestsBoundedBy (even odd spare)
open GaussianFoundations.Galois (SubField)
open Grand.Volume (Exact)
open scoped NNReal
variable {Ω L : Lin} [Tensor Ω] [Complete Ω] [Products Ω] [Tensor L] [Complete L] [Products L] {k : SubField Ω} [Exact k] {Z G : Type} [MetricSpace Z] [CompactSpace Z]
  [MeasurableSpace Z] [BorelSpace Z] [Group G] [TopologicalSpace G] [MulAction G Z] (B : Banded k Z G) {r ε θ : ℝ} {m : ℕ} {T : Set Site} {ℓ ℓ' : Measure Z} {f : Z → ℝ}

variable (L) in
structure Rep where
  ρ : B.ring →+* Op L
  smul (g : Laurent.Sym) (x) : ρ (g • x) = spare g • ρ x

structure IsLength (N : B.ring → ℝ) (ℓ : Measure Z) : Prop where
  prob : IsProbabilityMeasure ℓ
  le (x) : integral ℓ (‖B.res · x‖) ≤ N x

open Classical in
def length (N : B.ring → ℝ) : Measure Z := if h : ∃ ℓ, B.IsLength N ℓ then h.choose else B.μ

instance (N) : IsProbabilityMeasure (B.length N) := by unfold length; split_ifs with h; exacts [h.choose_spec.prob, B.prob]

variable {B} {N : B.ring → ℝ}

theorem Rep.lies (M : B.Rep L) {x} (l : Lies T x) : Lies (.range odd ∪ even '' T) (M.ρ x) :=
  let ⟨_, sub, c, l⟩ := l.exists_countable
  (Op.lies_iff.2 ((on_even_iff c).2 fun g f => by rw [← Op.graph_smul, ← M.smul, l.fixed f])).mono (by gcongr)

theorem Rep.norm_mean (M : B.Rep L) {p x y} (i : p * p = p) (a : p ⫫ x) (b : p ⫫ y) : ‖M.ρ (B.con p * x + (1 - B.con p) * y)‖ = ‖p‖ * ‖M.ρ x‖ + (1 - ‖p‖) * ‖M.ρ y‖ := by
  have comm {p x} (a : p ⫫ x) : Commute (M.ρ (B.con p)) (M.ρ x) := Commute.map (x := B.con p) (y := x) (Subtype.ext (Apart.commute (x := (B.con p).1) (y := x.1)
    (a.imp fun _ => .imp (·.of fun g e => congrArg Subtype.val (show g • B.con p = _ by rw [← con_smul, e])) (·.of fun _ => congrArg Subtype.val)))) M.ρ
  have mul {p x} (a : p ⫫ x) : ‖M.ρ (B.con p) * M.ρ x‖ = ‖p‖ * ‖M.ρ x‖ := by
    obtain ⟨S, l, o⟩ := a.symm; obtain ⟨T, sub, c, l⟩ := l.exists_countable
    exact (Hall.norm_mul_wild (ρ := M.ρ.comp B.con) c (Hall.mem_wild.2 fun _ o => comm (Apart.symm ⟨T, l, o⟩)) (o.mono (Set.compl_subset_compl.2 sub))).trans (mul_comm ..)
  have j : M.ρ (B.con p) * M.ρ (B.con p) = M.ρ (B.con p) := by simp only [← map_mul, i]
  rw [← rank_one_sub i, ← mul a, ← mul (Apart.one.sub b)]
  simp only [map_add, map_mul, map_sub, RingHom.map_one]
  exact rank_add_of_blocks (e := M.ρ (B.con p)) (f := M.ρ (B.con p)) (by rw [← mul_assoc, j]) (by simp [← mul_assoc, mul_sub, j]) (by rw [(comm a).symm.right_comm, j])
    (by rw [(comm b).symm.right_comm]; simp [sub_mul, j])

theorem norm_mean {K : Type} [OpField K] {p x y : K} (i : p * p = p) (a : p ⫫ x) (b : p ⫫ y) : ‖p * x + (1 - p) * y‖ = ‖p‖ * ‖x‖ + (1 - ‖p‖) * ‖y‖ := by
  rw [rank_add_of_blocks (e := p) (f := p) (by rw [← mul_assoc, i]) (by simp [← mul_assoc, mul_sub, i]) (by rw [a.commute.symm.right_comm, i])
    (by rw [b.commute.symm.right_comm]; simp [sub_mul, i]), a.rank_mul, (Apart.one.sub b).rank_mul, rank_one_sub i]

theorem exists_mean (x y : B.ring) (h : θ ∈ Set.Icc 0 1) : ∃ z, (∀ σ, ‖B.res σ z‖ = θ * ‖B.res σ x‖ + (1 - θ) * ‖B.res σ y‖) ∧
    ∀ {L : Lin} [Tensor L] [Complete L] [Products L] (M : B.Rep L), ‖M.ρ z‖ = θ * ‖M.ρ x‖ + (1 - θ) * ‖M.ρ y‖ := by
  obtain ⟨p, i, rfl, a⟩ : ∃ p : Op k.lin, p * p = p ∧ ‖p‖ = θ ∧ p ⫫ (x, y) :=
    let ⟨p, i, e⟩ := exists_idempotent (Op k.lin) h.1 h.2; let ⟨g, a⟩ := exists_apart_copy p (x, y); ⟨g • p, by rw [← smul_mul', i], by simpa, a⟩
  rw [apart_prod] at a
  have res {x} (σ) (a : p ⫫ x) : B.res σ (B.con p) ⫫ B.res σ x :=
    ((a.of fun g e => by rw [← res_smul, ← con_smul, e]).symm.of fun g e => by rw [← res_smul, e]).symm
  exact ⟨B.con p * x + (1 - B.con p) * y, fun σ => by simpa using norm_mean (by simp only [← map_mul, i]) (res σ a.1) (res σ a.2),
    fun M => by simpa using M.norm_mean i a.1 a.2⟩

theorem Rep.exists_length (M : B.Rep L) (z : 0 ≤ r) (h : ∀ x, 1 - ‖M.ρ x‖ ≤ r * lack B.μ x) : ∃ ℓ, B.IsLength (‖M.ρ ·‖) ℓ := by
  have := nonempty_of_isProbabilityMeasure B.μ
  obtain ⟨ℓ, prob, -, l⟩ := Nullstellensatz.DeFinettiTheory.exists_regular (𝒞 := .range fun x : B.ring => (⟨(‖M.ρ x‖ - ‖B.res · x‖), by fun_prop⟩ : C(Z, ℝ)))
    (by rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ a b p q e
        obtain rfl := eq_sub_of_add_eq' e
        exact (exists_mean x y ⟨p, sub_nonneg.1 q⟩).imp fun _ h => ContinuousMap.ext fun σ => by simp [h.1, h.2]; ring) ⟨0, by ext; simp⟩ <| by
    rintro _ ⟨x, rfl⟩
    obtain ⟨σ, -, least⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty (continuous_res x).norm.continuousOn
    refine ⟨σ, sub_nonneg.2 (le_of_forall_pos_le_add fun _ p => ?_)⟩
    obtain ⟨ε, pos, small⟩ := exists_pos_mul_lt p r
    obtain ⟨p, i, e⟩ := exists_idempotent (Op k.lin) (norm_nonneg (B.res σ x)) (Laurent.rank_le_one _)
    obtain ⟨a, b, l⟩ := exists_block (x := x) i (fun τ => e.trans_le (least (Set.mem_univ τ))) pos
    have := h (a * x * b + B.con (1 - p))
    grw [lack, integral_le (g := fun _ => ε) fun σ => sub_le_comm.1 (l σ), map_add, norm_add_le, map_mul, map_mul, rank_mul_le_mid, norm_con, rank_one_sub i] at this
    simp at this; linarith
  exact ⟨ℓ, prob, fun x => by simpa using (l _ ⟨x, rfl⟩).trans_eq (integral_sub (integrable_const ‖M.ρ x‖) (integrable (continuous_res x).norm))⟩

theorem Below.isLength {M : B.Rep L} (h : B.Below r m (‖M.ρ ·‖)) : B.IsLength (‖M.ρ ·‖) (B.length (‖M.ρ ·‖)) := by
  have := M.exists_length (zero_le_one.trans h.one_le) h.corank_le
  rw [length, dite_eq_left this]; exact this.choose_spec

theorem isLength_box (m) : B.IsLength (B.depth m) B.μ := ⟨B.prob, fun x => by
  simpa only [lack_eq, probReal_univ, sub_le_sub_iff_left] using (B.box m).corank_le (by positivity) x⟩

theorem IsLength.real_le (h : B.IsLength N ℓ) {x C} (l : ∀ σ ∈ C, 1 ≤ ‖B.res σ x‖) : ℓ.real C ≤ N x :=
  have := h.prob
  (measureReal_mono l).trans (le_trans (by simpa using! mul_meas_ge_le_integral_of_nonneg (μ := ℓ) (f := (‖B.res · x‖)) (.of_forall fun _ => norm_nonneg _) (by fun_prop) 1) (h.le x))

variable (B) in
theorem exists_apart (m) {C D : Set Z} (c : IsClosed C) (d : IsClosed D) (dis : Disjoint C D) (p : 0 < ε) : ∃ x : B.ring,
    ∀ {L : Lin} [Tensor L] [Complete L] [Products L] {ρ : B.ring →+* Op L} {r ℓ}, B.Below r m (‖ρ ·‖) → B.IsLength (‖ρ ·‖) ℓ → ℓ.real C ≤ ‖ρ x‖ ∧ ‖ρ x‖ ≤ 1 - ℓ.real D + r * ε := by
  obtain ⟨n, x, y, X, a, b, u, v, keeps, into, kills⟩ := B.apart m c d dis (half_pos p)
  obtain ⟨⟨x', a⟩, y', b⟩ := And.intro a.exists_square b.exists_square
  have key {x v} (q : Squares n x v) {U V} (u : ∀ a, Keeps ((B.box m).ρ a) U) (w : ∀ a, Keeps ((B.box m).ρ a) V) := q.excess_img_le_mul_of_squares u w
  have s := key a (U := ⊤) (fun _ => le_top) keeps
  have t := key b (V := ⊥) keeps (by simp [Keeps])
  have small := rk_le_rk_add_excess (img ((B.box m).ρ y') (img ((B.box m).ρ x') ⊤)) (img ((B.box m).ρ y') X)
  simp only [excess_bot₂] at t
  grw [Stable.exc_img_img_le, s, t, img_top, img_top, into, kills, img_range, ← map_mul, add_halves, Op.rk_range] at small
  refine ⟨x', fun {L _ _ _ ρ r ℓ} h l => ⟨l.real_le (by simpa only [a.norm]), ?_⟩⟩
  have := (h (y' * x')).1.trans (mul_le_mul_of_nonneg_left small (zero_le_one.trans h.one_le))
  simp only [map_mul] at this
  linarith [rank_sylvester (ρ y') (ρ x'), l.real_le (x := y') (C := D) (by simpa only [b.norm])]

theorem exists_closed (ν : Measure Z) [IsFiniteMeasure ν] {E} (m : MeasurableSet E) (p : 0 < ε) : ∃ C ⊆ E, IsClosed C ∧ ν.real E ≤ ν.real C + ε :=
  (m.exists_isClosed_lt_add (measure_ne_top ν E) (ENNReal.ofReal_pos.2 p).ne').imp fun _ h => ⟨h.1, h.2.1, by
    simpa [ENNReal.toReal_add, p.le] using! ENNReal.toReal_mono (by finiteness) h.2.2.le⟩

namespace IsLength
variable {ρ : B.ring →+* Op L} (l : B.IsLength (‖ρ ·‖) ℓ) (h : B.Below r m (‖ρ ·‖)) {E : Set Z}
include l h

theorem real_le_mul {L' : Lin} [Tensor L'] [Complete L'] [Products L'] {ρ' : B.ring →+* Op L'} {r' c} (l' : B.IsLength (‖ρ' ·‖) ℓ') (h' : B.Below r' m (‖ρ' ·‖))
    (z : 0 ≤ c) (le : ∀ x, ‖ρ x‖ ≤ c * ‖ρ' x‖) (meas : MeasurableSet E) : ℓ.real E ≤ c * ℓ'.real E := le_of_forall_pos_le_add fun _ p => by
  obtain ⟨ε, p, small⟩ := exists_pos_mul_lt p (1 + c * (1 + r'))
  have := l.prob; have := l'.prob
  obtain ⟨⟨C, a, x, u⟩, D, b, y, v⟩ := And.intro (exists_closed ℓ meas p) (exists_closed ℓ' meas.compl p)
  obtain ⟨w, key⟩ := B.exists_apart m x y (disjoint_compl_right.mono a b) p
  rw [probReal_compl_eq_one_sub meas] at v
  grw [u, (key h l).1, le, (key h' l').2]; nlinarith

theorem unique (l' : B.IsLength (‖ρ ·‖) ℓ') : ℓ = ℓ' :=
  have := l.prob; have := l'.prob
  Measure.ext fun _ e => (measureReal_eq_measureReal_iff (by finiteness) (by finiteness)).1 <|
    le_antisymm (by simpa using l.real_le_mul h l' h zero_le_one (by simp) e) (by simpa using l'.real_le_mul h l h zero_le_one (by simp) e)

theorem real_le' (e : MeasurableSet E) : ℓ.real E ≤ r * B.μ.real E := l.real_le_mul h (isLength_box m) (B.below_box m) (zero_le_one.trans h.one_le) (h · |>.1) e

theorem le_smul : ℓ ≤ r.toNNReal • B.μ := Measure.le_iff.2 fun _ e =>
  have := l.prob
  (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).1 (by simpa [zero_le_one.trans h.one_le] using! l.real_le' h e)

end IsLength

theorem integrable_of_mem (ν : Measure Z) [IsFiniteMeasure ν] (meas : Measurable f) (mem : ∀ σ, f σ ∈ Set.Icc 0 1) : Integrable f ν :=
  .of_mem_Icc 0 1 meas.aemeasurable (.of_forall mem)

variable (B) in
theorem exists_integral (m) (meas : Measurable f) (mem : ∀ σ, f σ ∈ Set.Icc 0 1) (p : 0 < ε) : ∃ x : B.ring,
    ∀ {L : Lin} [Tensor L] [Complete L] [Products L] {M : B.Rep L} {r}, B.Below r m (‖M.ρ ·‖) → |‖M.ρ x‖ - integral (B.length (‖M.ρ ·‖)) f| ≤ r * ε := by
  obtain ⟨n, l⟩ := exists_pow_lt_of_lt_one p (show (2 / 3 : ℝ) < 1 by norm_num)
  induction n generalizing f ε with
  | zero => exact ⟨0, fun {L _ _ _ M r} h => by
      have := norm_integral_le_of_norm_le_const (μ := B.length (‖M.ρ ·‖)) (f := f) (C := 1) (.of_forall fun σ => (abs_of_nonneg (mem σ).1).trans_le (mem σ).2)
      simp at this l ⊢; nlinarith [h.one_le]⟩
  | succ n ih =>
    have e : MeasurableSet {σ | 1 ≤ 2 * f σ} := measurableSet_le measurable_const (by fun_prop)
    set E := {σ | 1 ≤ 2 * f σ}
    obtain ⟨x, h⟩ := ih (f := fun σ => 2 * f σ - E.indicator 1 σ) (ε := 3 / 2 * ε) ((meas.const_mul 2).sub (measurable_one.indicator e))
      (fun σ => by have := mem σ; simp [Set.indicator, E]; grind) (by positivity) (by rw [pow_succ] at l; linarith)
    have q : 0 < ε / 4 := by positivity
    obtain ⟨⟨C, a, c, u⟩, D, b, d, v⟩ := And.intro (exists_closed B.μ e q) (exists_closed B.μ e.compl q)
    obtain ⟨y, key⟩ := B.exists_apart m c d (disjoint_compl_right.mono a b) q
    obtain ⟨z, -, eq⟩ := exists_mean x y (θ := 1 / 2) (by norm_num)
    refine ⟨z, fun {L _ _ _ M r} low => ?_⟩
    have near {C E} (a : C ⊆ E) (c : IsClosed C) (e : MeasurableSet E) (u : B.μ.real E ≤ B.μ.real C + ε / 4) :
        (B.length (‖M.ρ ·‖)).real E ≤ (B.length (‖M.ρ ·‖)).real C + r * (ε / 4) := by
      have := low.isLength.real_le' low (e.diff c.measurableSet)
      rw [measureReal_sdiff a c.measurableSet, measureReal_sdiff a c.measurableSet] at this; nlinarith [low.one_le]
    have s := near b d e.compl v
    specialize h low
    rw [integral_sub ((integrable_of_mem _ meas mem).const_mul 2) (Integrable.indicator (by exact integrable_const _) e), integral_const_mul, integral_indicator_one e, abs_le] at h
    rw [probReal_compl_eq_one_sub e] at s
    rw [eq, abs_le]; constructor <;> linarith [near a c e u, key low low.isLength]

end FormsAsCovers.Summit.Prime.Banded
