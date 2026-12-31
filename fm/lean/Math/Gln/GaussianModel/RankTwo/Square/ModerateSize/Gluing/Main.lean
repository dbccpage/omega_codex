import Gln.GaussianModel.RankTwo.Square.ModerateSize.Gluing.Defs
import Gln.GaussianModel.RankTwo.Square.ModerateSize.Gluing.PrescribedTaylorSeries
import Gln.GaussianModel.RankTwo.Square.ModerateSize.RationalFunctions

noncomputable section
namespace RankTwoForms.Square.Moderate.Glue
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers GaussianFoundations.Places Lin.Sub Filter Topology Set Real

theorem exists_slow {I : Type} {l : Filter I} {t : I → ℝ} {p : ℕ → I → Prop} (tt : Tendsto t l atTop) (h : ∀ k, ∀ᶠ i in l, p k i) :
    ∃ k, Tendsto k l atTop ∧ ∀ᶠ i in l, p (k i) i := by
  classical exact ⟨fun i => Nat.findGreatest (p · i) ⌊t i⌋₊, tendsto_atTop.2 fun k => ((h k).and (tt.eventually_ge_atTop k)).mono fun _ h =>
    Nat.le_findGreatest (Nat.le_floor h.2) h.1, (h 0).mono fun i => Nat.findGreatest_spec (P := (p · i)) (Nat.zero_le _)⟩

theorem eventually_small {I : Type} {l : Filter I} {k : I → ℕ} {ε : ℝ} (h : Tendsto k l atTop) (e : 0 < ε) (c : ℝ) : ∀ᶠ i in l, c * (1 / (k i + 1)) ≤ ε :=
  h.eventually ((tendsto_one_div_add_atTop_nhds_zero_nat.const_mul c).eventually_le_const (by simpa))

variable {L : Lin} [World L] [Sheaves L] [Places L] {ι : Type} [Finite ι] {Θ : Integers.Theta L} {Q : Square Θ} [Q.Crossings] [Q.Taylor]
  {P : SubField L} {A : Posn → L.Sub ι} {ε H G : ℝ} {s : Posn}

theorem sized_shift (a : Q.Sized P ε H A) (g : exp |s.1| * H ≤ G) : Q.Sized P ε G fun t => A (t + s) := by
  have p := a.pos
  have le : H ≤ G := (le_mul_of_one_le_left p.le (one_le_exp (abs_nonneg _))).trans g
  have up : exp s.1 * H ≤ G := by grw [← g, ← le_abs_self]
  have late {t : Posn} (h : G ≤ exp t.1) : H ≤ exp (t + s).1 := by grw [Prod.fst_add, exp_add, ← h, ← g, ← neg_le_abs, exp_neg]; field_simp; rfl
  refine ⟨a.isFn.add_const s, fun η e => ⟨?_, ?_⟩, a.continuous.comp (continuous_add_const s), a.one_le.trans le,
    fun h => (a.low (late h)).mono le_rfl (by grw [Prod.fst_add, exp_add, ← up]; linarith),
    fun h k => a.dist_le (late h) (by grw [add_sub_add_right_eq_sub, k, ← le]), fun {t} h => ?_⟩
  · exact ((Posn.tendsto_add_atBot s).eventually (a.costs η e).1).mono fun _ h => h.mono le_rfl (by linarith)
  · refine ((Posn.tendsto_add_atTop s).eventually (a.costs (min η (η / exp s.1)) (by positivity)).2).mono fun _ h => h.mono (min_le_left ..) ?_
    grw [min_le_right, Prod.fst_add, exp_add, ← up]; exact le_of_eq (by field)
  have := p.trans_le le
  have e : Q.drift G⁻¹ (fun t => A (t + s)) t = Q.drift (G⁻¹ * exp (-s.1)) A (t + s) := by
    simp only [drift, taylor, add_right_comm _ s, mul_assoc, ← exp_add, Prod.fst_add, neg_add_cancel_comm_assoc]
  exact e ▸ (drift_mono a.isFn (by positivity) (by grw [← g, ← neg_le_abs]; field_simp; rfl) _).trans (a.drift_le (late h))

variable (Q) [Q.Kernels] [Q.FarImages] [Q.Interpolation] [HasCopies L]

theorem exists_glued : ∃ C : ℕ, ∀ {ι : Type} [Finite ι] {P} {A : Posn → L.Sub ι} {ε H : ℝ}, Θ.field ≤ P → Q.Sized P ε H A → Nat.card ι + 2 ≤ H → H⁻¹ ≤ ε →
    ∃ B, (∀ t, P (B t)) ∧ Q.Sized P ε (H ^ C) B ∧ Q.Save (H ^ C) fun x => H ^ C ≤ exp (log x.1) → ∀ σ : Posn, σ.1 - log x.1 ∈ Icc 0 2 →
      Q.reductionRankModulo x H (B σ) (A x.1.frob) + Q.reductionRankModulo x H (A x.1.frob) (B σ) ≤ (8 * overlap + 32) * ε := by
  obtain ⟨C, patch⟩ := exists_patch Q
  obtain ⟨D, agrees⟩ := Sized.agrees Q
  refine (exists_pow fun H => ((27 * H) ^ C + 27 * H) * 3 +
    (2 * (2 * (2 * (27 * H)) + 1)) ^ boxDim * (((27 * H) ^ C + 27 * H) ^ D + ((27 * H) ^ C + 27 * H) ^ D)).imp fun E hE ι _ P A ε H le a card small => ?_
  have two : 2 ≤ H := le_trans (by simp) card
  replace hE := hE H two
  obtain ⟨s, net⟩ := Net.exists (H := 27 * H) (by positivity)
  have short : 4 * (27 * H)⁻¹ ≤ H⁻¹ := by field_simp; norm_num
  have less : (27 * H)⁻¹ ≤ H⁻¹ := by gcongr; linarith
  have nine : exp 2 ≤ 9 := by grw [← one_add_one_eq_two, exp_add, exp_one_lt_three, exp_one_lt_three]; norm_num
  have sized (i : s) : Q.Sized P ε (27 * H) fun t => A (t + -i.1) := sized_shift a (by
    grw [Prod.fst_neg, abs_neg, abs_of_nonneg (net.mem i).1, (net.mem i).2, nine]; linarith)
  obtain ⟨B, m, b, k⟩ := patch (r := grk A) le net sized
    (fun i => tendsto_nhds_unique (sized i).isFn.tendsto_rk (a.isFn.tendsto_rk.comp (Posn.tendsto_add_cocompact _)))
    (fun i j d => ((tendsto_exp_atTop.comp (Posn.tendsto_atTop.1 (Posn.tendsto_add_atTop (-i.1)))).eventually_ge_atTop H).mono fun t h => a.dist_le h (by
      rw [← dist_eq_norm, dist_add_left, dist_neg_neg]; exact d.le.trans short))
    (by linarith) (less.trans small) a.pos (by linarith)
  obtain ⟨h, e⟩ : ∃ h, (27 * H) ^ C + 27 * H = exp h := ⟨_, (exp_log (by positivity)).symm⟩
  have big : 27 * H ≤ exp h := e ▸ le_add_of_nonneg_left (by positivity)
  replace b := b.mono le_rfl (G := exp h) (by linarith)
  rw [e] at hE
  have three : exp h * 3 ≤ H ^ E := le_trans (le_add_of_nonneg_right (by positivity)) hE
  have key (i) := have a := ((sized i).mono le_rfl big).toTop; have e := (inv_anti₀ (by positivity) big).trans (less.trans small)
    (agrees b.toTop a (by linarith) e).and (agrees a b.toTop (by linarith) e)
  refine ⟨B, m, b.mono le_rfl (by linarith), (Save.all (s := .univ) fun i _ => key i).mono (le_trans (le_add_of_nonneg_of_le (by positivity)
    (by grw [Finset.card_univ, Fintype.card_coe, net.card_le])) hE) fun x _ u late σ z => ?_⟩
  obtain ⟨i, close⟩ := net.covers (ξ := σ - x.1.frob) z
  replace k := k _ i z.1 close
  obtain ⟨u, v⟩ := u i (Finset.mem_univ _)
  have h1 : h + 1 ≤ log x.1 := exp_le_exp.1 (by grw [exp_add, exp_one_lt_three, three, late])
  have h2 : |σ.1 - log x.1| ≤ h := by rw [abs_of_nonneg z.1]; exact z.2.trans (exp_le_exp.1 (by linarith))
  have h3 : |log H| ≤ h := by rw [abs_of_nonneg (log_nonneg a.one_le), log_le_iff_le_exp a.pos]; linarith
  have d := a.dist_le (s := σ + -i.1) (t := x.1.frob) (by rw [RayPrime.frob_fst]; linarith) (by
    rw [← sub_eq_add_neg, sub_right_comm, ← dist_eq_norm]; exact close.le.trans less)
  linarith only [abs_le.1 (u σ (by linarith [z.1]) H a.pos h2 h3), abs_le.1 (v σ (by linarith [z.1]) H a.pos h2 h3), k, d, dist_self (B σ),
    abs_le.1 (Q.abs_reductionRankModulo_sub_le x H (B σ) (A (σ + -i.1)) (B σ) (A x.1.frob)), abs_le.1 (Q.abs_reductionRankModulo_sub_le x H (A (σ + -i.1)) (B σ) (A x.1.frob) (B σ))]

instance gluing : Q.Gluing where
  glue {I ι _ P l t d A} le a depth := by
    obtain ⟨C, glued⟩ := exists_glued Q
    have key {δ} (p : 0 < δ) : ∀ᶠ i in l, ∃ B : {B : Posn → L.Sub ι // Q.IsFn P B ∧ ∀ t, P (B t)}, Q.Sized P δ (exp (C * δ * t i)) B.1 ∧
        Q.Save (exp (C * δ * t i)) fun x => C * δ ≤ 1 → t i ≤ log x.1 → ∀ σ : Posn, σ.1 - log x.1 ∈ Icc 0 2 →
          Q.reductionRankModulo x (d i) (B.1 σ) (A i x.1.frob) + Q.reductionRankModulo x (d i) (A i x.1.frob) (B.1 σ) ≤ (8 * overlap + 34) * δ := by
      filter_upwards [a.near δ p, depth δ p, eventually_big a.tendsto p (Nat.card ι + 2)] with i ⟨A', a, near⟩ depth ⟨card, small, two⟩
      obtain ⟨B, m, b, k⟩ := glued le a card small
      rw [← exp_nat_mul, ← mul_assoc] at b k
      refine ⟨⟨B, b.isFn, m⟩, b, k.mono le_rfl fun x _ h c late σ z => ?_⟩
      grw [Q.reductionRankModulo_mono_depth (B σ) _ depth, Q.reductionRankModulo_mono_depth _ (B σ) depth]
      linarith [h (by gcongr; nlinarith) σ z, near x.1.frob late, dist_self (B σ), abs_le.1 (Q.abs_reductionRankModulo_sub_le x (exp (δ * t i)) (B σ) (A i x.1.frob) (B σ) (A' x.1.frob)),
        abs_le.1 (Q.abs_reductionRankModulo_sub_le x (exp (δ * t i)) (A i x.1.frob) (B σ) (A' x.1.frob) (B σ))]
    obtain ⟨k, slow, h⟩ := exists_slow a.tendsto fun k => key (δ := 1 / (k + 1)) (by positivity)
    have : Nonempty {B : Posn → L.Sub ι // Q.IsFn P B ∧ ∀ t, P (B t)} := ⟨fun _ => ⊤, .const (Class.top _), fun _ => Class.top _⟩
    obtain ⟨B, h⟩ := Filter.skolem.1 h
    refine ⟨fun i => (B i).1, ⟨a.tendsto, .of_forall fun i => (B i).2.1, fun ε e => ?_⟩, fun i => (B i).2, fun ε e => ?_⟩
    · filter_upwards [h, eventually_small slow e 1, eventually_small slow e C, a.tendsto.eventually_ge_atTop 0] with i h u v z
      exact ⟨_, h.1.mono (by linarith) (by gcongr), by simp [e.le]⟩
    obtain ⟨c, -, w⟩ := Q.exists_window e
    filter_upwards [h, eventually_small slow e (8 * overlap + 34), eventually_small slow one_half_pos C, eventually_big a.tendsto one_half_pos c] with i h u v ⟨g, _, two⟩ s late
    refine le_trans ?_ (w _ s _ h.2 (one_le_exp (by positivity)) (by grw [g, v, ← exp_add]; gcongr; linarith))
    simp only [window_apply]; gcongr 3 with p m
    exact fun _ ⟨σ, z, n⟩ h => n.not_ge ((h (by linarith) (late.trans (mem_primesIn.1 m).1) σ z).trans u)
  shift {I ι _ P l t ξ A c} a h := ⟨a.tendsto, a.isFn.mono fun _ h => h.add_const _, fun ε e => by
    filter_upwards [h, a.near _ (half_pos e), eventually_big a.tendsto (half_pos e) (exp c)] with i ⟨z, h⟩ ⟨B, b, d⟩ g
    exact ⟨_, sized_shift (s := ξ i) (b.mono (by linarith) le_rfl) (by grw [abs_of_nonneg z, h, g.1, ← exp_add, ← add_mul, add_halves]),
      fun σ s => (d _ (le_add_of_le_of_nonneg s z)).trans (by linarith)⟩⟩
  diagonal {I ι _ P l t A p} a h := by
    obtain ⟨k, slow, h⟩ := exists_slow (a 0).tendsto fun k => (h k).and ((a k).isFn.and ((a k).near (1 / (k + 1)) (by positivity)))
    refine ⟨k, slow, h.mono fun _ h => h.1, (a 0).tendsto, h.mono fun _ h => h.2.1, fun ε e => ?_⟩
    filter_upwards [h, eventually_small slow e 1, (a 0).tendsto.eventually_ge_atTop 0] with i ⟨_, _, B, b, d⟩ u z
    rw [one_mul] at u
    exact ⟨B, b.mono u (by gcongr), fun σ s => (d σ s).trans u⟩

end RankTwoForms.Square.Moderate.Glue
