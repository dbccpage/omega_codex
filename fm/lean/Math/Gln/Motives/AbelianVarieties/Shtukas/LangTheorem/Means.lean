import Gln.Motives.AbelianVarieties.Shtukas.Count.Mean
import Gln.Motives.AbelianVarieties.Shtukas.LangTheorem.Marks
import Gln.Motives.AbelianVarieties.Shtukas.Average.Defs
import Gln.Motives.AbelianVarieties.Shtukas.Basic.Measure
open scoped FiniteCoverTheory.Flags

noncomputable section
namespace ShtukaTheory.Lang
open FiniteCoverTheory.Flags hiding dist_sq_eq gap_dil displ_second clip_apply₂ step_eq_top step_eq_bot inf_apply_le_add_apply gap_eq_integral d1_eq_integral len_eq_integral pair_eq_integral pair_indic Steps clamp quadrilateral d1_sq_le dist_sq_le_d1 dist_sq_eq_calls excess_add_add_le pair_supermodular dist_sq_clamp tendsto_truncation excess_map_add_independent_of_capped
open AbelianMotives.Flags Filter _root_.ShtukaTheory.Count Function MeasureTheory Topology

section
variable {N S : System} {α β : Type} [Fintype α] [Fintype β] {μ : α → ℝ} {Ψ : Rule N S α}

theorem mean_comp (h : IsMean μ Ψ) (π : α → β) {ν : β → ℝ} (p : ∀ b, 0 ≤ ν b)
    (e : ∀ f : β → ℝ, ∑ a, μ a * f (π a) = ∑ b, ν b * f b) : IsMean ν fun Ω C => Ψ Ω fun a => C (π a) where
  nonneg := p
  total := by simpa [h.total] using (e 1).symm
  mono k := h.mono fun _ => k _
  move _ _ := h.move ..
  zero _ := h.zero _
  len_eq C := (h.len_eq _).trans (e fun b => GaussianFoundations.Flag.mean (C b))
  shift_eq C c := e c ▸ h.shift_eq ..
  oplus _ _ := h.oplus ..
  le_pair C c q := (e fun b => GaussianFoundations.Flag.pair (C b) _).ge.trans (h.le_pair _ c q)

theorem flow_option (ex : S.Exact) {Λ : ℝ → Rule N S α} (h : IsFlow μ Λ) :
    IsFlow (fun a : Option α => a.elim 2⁻¹ (2⁻¹ * μ ·))
      fun s Ω C => ((2⁻¹ : ℝ) • ((Λ s Ω fun a => C (some a)) + (Λ s Ω fun _ => C none))) where
  mean hs := by
    have m := h.mean hs
    have := (mean_comp m some (ν := (·.elim 0 μ)) (by rintro (_ | a) <;> simp [m.nonneg]) (by simp)).chord ex
      (mean_comp m (fun _ => none) (ν := (·.elim 1 0)) (by rintro (_ | a) <;> simp) (by simp [m.sum_const]))
      ⟨2⁻¹, by norm_num, by norm_num⟩
    convert this using 2 with a Ω
    · cases a <;> norm_num
    · ext1 C; rw [chord_eq_smul_add_smul, flag_smul_add]; norm_num
  dil_eq C hs hw := by rw [h.dil_eq _ hs hw, h.dil_eq _ hs hw, ← flag_smul_add, dil_comm]

end

theorem exists_flow [HeightAverageLaws] (W : HeightedPlaceSystem) {S : System} (r : W.Hom S) (w : Weight) {O : Type} {g : AlgebraicPrime → O}
    (hg : AlgebraicPrime.LocConst g) : ∃ (α : Type) (_ : Fintype α) (μ : α → ℝ) (Λ : ℝ → Rule W.toSystem S α) (u : α → AlgebraicPrime),
      IsFlow μ Λ ∧ ∀ s Ω (C : O → W.Flag Ω), Λ s Ω (fun a => C (g (u a))) = r.flag (W.avg w s fun v => C (g v)) := by
  classical
  let f v : WithZero O := if w.d v = 0 then 0 else g v
  have sf : AlgebraicPrime.Simple f := w.simple.map_loc hg (fun d (x : O) => if d = 0 then (0 : WithZero O) else x) (by simp)
  let _ := sf.finite_range.fintype
  let a := Set.rangeFactorization f
  have la : AlgebraicPrime.LocConst a := sf.loc.imp fun _ h g m v => Subtype.ext (h g m v)
  have mk {γ : Type} (C : Set.range f → γ) : w.Marks fun v => C (a v) := la.marks.comp C
  let μ b := ∫ v, (if a v = b then 1 else 0 : ℝ) ∂w.law
  have int (c : Set.range f → ℝ) : ∫ v, c (a v) ∂w.law = ∑ b, μ b * c b := by
    simp only [μ, ← integral_mul_const]
    rw [← integral_finsetSum _ fun b _ => w.integrable_law (la.imp fun _ h g m v => by simp only [h g m v])]
    simp
  refine ⟨_, inferInstance, μ, fun s _ C => r.flag (W.avg w s fun v => C (a v)), fun b => b.2.choose,
    ⟨fun {s} hs => ⟨fun b => integral_nonneg fun v => by positivity, by simpa using (int 1).symm,
      fun k => r.flag_mono (W.avg_mono (mk _) (mk _) fun _ _ => k _), fun e C => ?_, fun Ω _ _ => ?_, fun C => ?_,
      fun C c => ?_, fun C C' => ?_, fun {Ω ι _ _ _ q} C c hq => ?_⟩, fun C hs hw => ?_⟩, fun s Ω C => ?_⟩
  · rw [W.avg_move e (mk _), r.flag_move]
  · rw [W.avg_zero, r.flag_zero]
  · rw [r.len_flag, W.len_avg hs (mk _), int fun b => GaussianFoundations.Flag.mean (C b)]
  · rw [W.avg_shift hs (mk _) (la.marks.comp c), r.flag_shift, int]
  · rw [W.avg_oplus (mk _) (mk _), r.flag_oplus _ _ W.exact]
  · rw [← int fun b => GaussianFoundations.Flag.pair (C b) _, ← r.flag_chart hq]
    refine le_trans ?_ (r.le_pair_flag _ _)
    simpa using W.le_pair_avg hs (mk C) le_rfl ((W.height_chart c hq).trans_le bot_le)
  · rw [W.avg_dil _ hs hw, r.flag_dil]
  · refine congrArg _ (W.avg_congr fun v hv => congrArg C ?_)
    have : f (a v).2.choose = f v := (a v).2.choose_spec
    refine (fun u (this : f u = f v) => (?_ : g u = g v)) _ this
    simp only [f, hv, if_false] at this
    split_ifs at this <;> simpa using this

variable {I : Index}

theorem uniform_tame {L : I → Type} [∀ i, CompleteLattice (L i)] [∀ i, GaussianFoundations.RankLattice (L i)] [∀ i, CompleteSpace (L i)] {α : I → Type} [∀ i, Nonempty (α i)] {C : ∀ i, α i → GaussianFoundations.Flag (L i)}
    (h : ∀ a : ∀ i, α i, I.Tame fun i => C i (a i)) {ε : ℝ} (hε : 0 < ε) :
    ∃ b : ℝ, ∀ᶠ i in I.𝒰, ∀ a, ∃ z, (z ∈ Set.Icc (GaussianFoundations.Flag.const (-(b * √(I.U i)))) (GaussianFoundations.Flag.const (b * √(I.U i)))) ∧ dist (C i a) z ≤ ε * √(I.U i) := by
  have mono {i b b'} {z : GaussianFoundations.Flag (L i)} (le : b ≤ b') (k : z ∈ Set.Icc (GaussianFoundations.Flag.const (-(b * √(I.U i)))) (GaussianFoundations.Flag.const (b * √(I.U i)))) :
      z ∈ Set.Icc (GaussianFoundations.Flag.const (-(b' * √(I.U i)))) (GaussianFoundations.Flag.const (b' * √(I.U i))) :=
    FiniteCoverTheory.Flags.InCap.mono k (by gcongr) (by gcongr)
  by_contra no
  simp only [not_exists, ← Ultrafilter.eventually_not, not_forall] at no
  obtain ⟨a, ha⟩ := I.saturated (α := α) (P := fun k i a => ∀ z, ¬ ((z ∈ Set.Icc (GaussianFoundations.Flag.const (-(k * √(I.U i)))) (GaussianFoundations.Flag.const (k * √(I.U i)))) ∧
      dist (C i a) z ≤ ε * √(I.U i))) fun n => (I.skolem (no n)).imp fun a h k le =>
    h.mono fun i h z e => h z ⟨mono (Nat.cast_le.2 le) e.1, e.2⟩
  obtain ⟨b, hb, e⟩ := h a ε hε
  obtain ⟨i, e, k⟩ := (e.and (ha ⌈b⌉₊)).exists
  exact k _ ⟨mono (Nat.le_ceil b) (clip_mem_Icc_const _ (neg_le_self (by positivity))), e⟩

variable {N S : I → System} {eN : ∀ i, (N i).Exact} {eS : ∀ i, (S i).Exact} {α : I → Type} [∀ i, Fintype (α i)]
  {μ : ∀ i, α i → ℝ} {Ψ : ∀ i, Rule (N i) (S i) (α i)} {X X' : I → Type} [∀ i, AddCommGroup (X i)]
  [∀ i, AddCommGroup (X' i)] [∀ i, Finite (X i)] {C : ∀ i, α i → (N i).Flag (X i)}

theorem same_self {Ω : I → Type} {y z : ∀ i, (S i).Flag (Ω i)} :
    (Fibre.self I S eS).Same y z ↔ ∀ ε > 0, ∀ᶠ i in I.𝒰, dist (y i) (z i) ≤ ε * √(I.U i) := by
  have (c) (i) (y : (S i).Flag (Ω i)) : ((Fibre.self I S eS).red c i).flag y = y := FiniteCoverTheory.Flags.push_id y
  simp only [Fibre.Same, this]
  exact forall₂_congr fun ε _ => eventually_const (f := 𝓝[>] (0 : ℝ))
    (p := ∀ᶠ i in I.𝒰, dist (y i) (z i) ≤ ε * √(I.U i))

theorem nonempty_of_mean {N S : System} {α : Type} [Fintype α] {μ} {Ψ : Rule N S α} (h : IsMean μ Ψ) : Nonempty α := by
  by_contra! k
  simpa using h.total

variable (h : ∀ i, IsMean (μ i) (Ψ i))
include h

theorem mor_mean [∀ i, Finite (X' i)] {C' : ∀ i, α i → (N i).Flag (X' i)} {f : ∀ i, X i →+ X' i}
    (m : ∀ a : ∀ i, α i, (Fibre.self I N eN).Mor (fun i => C i (a i)) (fun i => C' i (a i)) f) :
    (Fibre.self I S eS).Mor (fun i => Ψ i _ (C i)) (fun i => Ψ i _ (C' i)) f := by
  have := fun i => nonempty_of_mean (h i)
  refine same_self.2 fun ε hε => (I.uniform (P := fun i a => dist ((N i).move (shear (f i)) ((N i).oplus (C i a) (C' i a)))
    ((N i).oplus (C i a) (C' i a)) ≤ ε * √(I.U i)) fun a => same_self.1 (m a) ε hε).mono fun i k => ?_
  rw [← (h i).oplus, ← (h i).move]
  exact (h i).dist_le k

theorem tame_mean [TameFlagLaws] (k : ∀ a : ∀ i, α i, I.Tame fun i => C i (a i)) : I.Tame fun i => Ψ i _ (C i) := by
  have := fun i => nonempty_of_mean (h i)
  refine Index.tame_of_approx fun ε hε => ?_
  obtain ⟨b, e⟩ := uniform_tame k hε
  obtain ⟨z, e⟩ := I.skolem (e.mono fun i => Classical.skolem.1)
  exact ⟨fun i => Ψ i _ (z i), Index.tame_of_inCap (e.mono fun i k => (h i).inCap fun a => (k a).1),
    e.mono fun i k => (h i).dist_le fun a => (k a).2⟩

omit h in
theorem mark_eq_chart {R X : Type} [CommRing R] [Adic R] [AddCommGroup X] [Finite X] {n r : ℕ}
    (e : X ≃+ (Fin r → Res R R n)) {t} (k : ∀ j, t j ≤ n) :
    ∃ (q : Fin 2 → Setoid X) (c : _), IsChart q ∧ ∀ N, mark N e t = N.chart q c := by
  have c := (isReading_cell_of_le e k).isChart
  exact ⟨_, _, c, fun N => (congrArg _ (N.whole_eq_chart c _)).trans (N.chart_add_chart₂ c _ _)⟩

omit h in
theorem hasDepth_mean {N S : System} {α X : Type} [Fintype α] [Finite X] [Nonempty X] {μ D : α → ℝ} {Ψ : Rule N S α}
    (h : IsMean μ Ψ) {C : α → N.Flag X} (k : ∀ a, HasDepth N (C a) (D a)) : HasDepth S (Ψ X C) (∑ a, μ a * D a) := fun b => by
  have le (b) : -b * ∑ a, μ a * D a ≤ GaussianFoundations.Flag.pair (Ψ X C) (S.whole X b) := by
    refine le_trans (le_of_eq ?_) (h.le_pair C _ isChart_bot)
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => (mul_left_comm ..).trans (congrArg _ (k a b).symm)
  have := GaussianFoundations.Flag.le_pair_add_left (S.whole X b) (S.whole X (-b)) (Ψ X C)
  simp only [S.whole_add_whole₂, add_neg_cancel, System.whole_zero, GaussianFoundations.Flag.pair_comm _ (Ψ X C), GaussianFoundations.Flag.pair_zero_right] at this
  linarith [le b, le (-b)]

theorem state_mean [TameFlagLaws] [StateTheory] (eN : ∀ i, (N i).Exact) {R : Type} [CommRing R] [Adic R] {n : I → ℕ} {r : ℕ}
    (hn : I.Modulus n) (k : ∀ i a, IsMark R (N i) (n i) r (C i a)) : (Fibre.self I S eS).State (fun i => Ψ i _ (C i)) ∧
      (Fibre.self I S eS).Mor (fun i => Ψ i _ (C i)) (fun i => (S i).whole (X i) (-1)) fun _ => .id _ := by
  choose D b using fun a : ∀ i, α i => state_mark (Fibre.self I N eN) eN hn fun i => k i (a i)
  have w := mor_mean (eS := eS) (C := C) (C' := fun i _ => (N i).whole (X i) (-1)) h fun a => (b a).mor_whole
  have z := mor_mean (eS := eS) (C' := C) (C := fun _ _ => 0) h fun a => (b a).zero
  simp only [(h _).const_whole, (h _).zero] at w z
  have tm := tame_mean (C := C) h fun a => (b a).tame
  choose e t ht eq using k
  refine ⟨⟨inferInstance, (b fun i => (nonempty_of_mean (h i)).some).sample, tm, ?_,
    mor_mean (eN := eN) h fun a => (b a).self, z, ⟨1, one_pos, w⟩, ?_⟩, w⟩
  · have (i) (a) : GaussianFoundations.Flag.mean (C i a) = 0 := by
      obtain ⟨q, c, hq, m⟩ := mark_eq_chart (e i a) (ht i a)
      rw [eq, m, (N i).len_chart hq]
    simp [(h _).len_eq, this]
  · have d (i) := hasDepth_mean (h i) (C := C i) fun a => eq i a ▸ hasDepth_mark (eN i) (e i a) (ht i a)
    have := (tm.normed.bounded_pair (Fibre.state_whole (φ := .self I S eS)
      (b fun i => (nonempty_of_mean (h i)).some).sample zero_le_one).normed).tendsto.neg
    rw [Fibre.pairing_of_self, Fibre.pairing_of_self, Index.lim_eq (this.congr fun i => ?_), neg_add_cancel]
    rw [d, d]; ring

omit h

variable {C : ∀ i, α i → (S i).Flag (X i)} [∀ i, Nonempty (α i)] {f : ∀ i, X i →+ X' i}

theorem mor_bar [∀ i, Finite (X' i)] {Y : ∀ i, (S i).Flag (X' i)}
    (m : ∀ a : ∀ i, α i, (Fibre.self I S eS).Mor (fun i => C i (a i)) Y f) :
    (Fibre.self I S eS).Mor (fun i => bar (C i)) Y f := by
  refine same_self.2 fun ε hε => (I.uniform (P := fun i a => dist ((S i).move (shear (f i)) ((S i).oplus (C i a) (Y i)))
    ((S i).oplus (C i a) (Y i)) ≤ ε * √(I.U i)) fun a => same_self.1 (m a) ε hε).mono fun i k => ?_
  rw [(Isometry.of_dist_eq (f := ((S i).oplus · (Y i))) fun _ _ => (S i).dist_oplus_left _ _ _ (eS i)).map_bar (C i),
    (Isometry.of_dist_eq ((S i).dist_move _)).map_bar]
  exact (bar_dist _ _).trans (Finset.expect_le Finset.univ_nonempty fun a _ => k a)

theorem rk_bar_le {d : ℝ} (st : ∀ a : ∀ i, α i, I.Normed fun i => C i (a i))
    (sb : (Fibre.self I S eS).State fun i => bar (C i))
    (k : ∀ a : ∀ i, α i, (Fibre.self I S eS).rk (fun i => C i (a i)) f ≤ d) :
    (Fibre.self I S eS).rk (fun i => bar (C i)) f ≤ d := by
  have nq : I.Normed fun i => (S i).quot (f i).ker := by
    obtain ⟨b, -, e⟩ := Index.Moderate.exists_log_le sb.sample
    refine .of_sq (C := b) (e.mono fun i e => le_trans ?_ e)
    rw [System.size_quot_sq]
    exact Real.log_le_log (Nat.cast_pos.2 Nat.card_pos) (Nat.cast_le.2 (Nat.le_of_dvd Nat.card_pos (AddSubgroup.index_dvd_card _)))
  simp only [Fibre.rk, Fibre.pairing_of_self, neg_le (b := d)] at k ⊢
  refine le_of_forall_lt_imp_le_of_dense fun b lt => ge_of_tendsto (sb.normed.bounded_pair nq).tendsto ?_
  refine (I.uniform (P := fun i a => b * I.U i ≤ GaussianFoundations.Flag.pair (C i a) ((S i).quot (f i).ker)) fun a =>
    (((st a).bounded_pair nq).tendsto.eventually_const_le (lt.trans_le (k a))).mono fun i =>
      (le_div_iff₀ (I.U_pos i)).1).mono fun i e => (le_div_iff₀ (I.U_pos i)).2 ?_
  exact bar_rel (fun (y _ : (S i).Flag (X i)) => b * I.U i ≤ GaussianFoundations.Flag.pair y ((S i).quot (f i).ker)) (y := fun _ => 0)
    (isClosed_le continuous_const (by simp -failIfUnchanged only [FiniteCoverTheory.Flags.pair_eq, FiniteCoverTheory.Flags.norm_eq_dist]; fun_prop))
    (fun _ _ a _ _ b t => le_trans (by nlinarith [t.2.1, t.2.2]) (pair_chord ..)) e

theorem same_bar [∀ i, DecidableEq (α i)] (st : ∀ a : ∀ i, α i, I.Normed fun i => C i (a i)) (B : ∀ i, Finset (α i))
    (hB : Tendsto (fun i => ((B i).card / Fintype.card (α i) : ℝ)) I.𝒰 (𝓝 0)) (a₀ : ∀ i, α i) :
    (Fibre.self I S eS).Same (fun i => bar (C i)) fun i => bar fun a => C i (if a ∈ B i then a₀ i else a) := by
  choose a ha using fun i => Finite.exists_max fun a => ‖C i a‖
  obtain ⟨K, hK⟩ := st a
  refine same_self.2 fun ε hε => ?_
  filter_upwards [hK, (hB.mul_const (2 * K)).eventually_le_const (u := ε) (by simpa)] with i k e
  refine (bar_dist _ _).trans ((Finset.expect_le_expect (g := fun j => if j ∈ B i then 2 * K * √(I.U i) else 0)
    fun j _ => ?_).trans ?_)
  · split_ifs
    · have := dist_triangle_right (C i j) (C i (a₀ i)) 0
      have a1 := ha i j; have a2 := ha i (a₀ i)
      simp -failIfUnchanged only [FiniteCoverTheory.Flags.norm_eq_dist] at *; linarith
    · simp
  · refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right e (Real.sqrt_nonneg _))
    rw [Finset.expect_eq_sum_div_card]; simp; ring

end ShtukaTheory.Lang
