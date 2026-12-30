import Gln.Motives.AbelianVarieties.Shtukas.Count.Defs
import Gln.Motives.AbelianVarieties.Shtukas.Chart.ReadingFlags
import Gln.Motives.AbelianVarieties.Shtukas.Chart.Product
open scoped FiniteCoverTheory.Flags

noncomputable section
namespace ShtukaTheory.Count
open FiniteCoverTheory.Flags hiding dist_sq_eq gap_dil displ_second clip_apply₂ step_eq_top step_eq_bot inf_apply_le_add_apply gap_eq_integral d1_eq_integral len_eq_integral pair_eq_integral pair_indic Steps clamp quadrilateral d1_sq_le dist_sq_le_d1 dist_sq_eq_calls excess_add_add_le pair_supermodular dist_sq_clamp tendsto_truncation excess_map_add_independent_of_capped
open AbelianMotives.Flags MeasureTheory Finset
open scoped BigOperators
variable {N S : System} {α : Type} [Fintype α] {μ μ' : α → ℝ} {Ψ Ψ' : Rule N S α}
  {Ω Ω' : Type} [Finite Ω] [Nonempty Ω] [Finite Ω'] [Nonempty Ω']

theorem oplus_chord (hS : S.Exact) (x x' : S.Flag Ω) (y y' : S.Flag Ω') (t : unitInterval) :
    S.oplus (chord x x' t) (chord y y' t) = chord (S.oplus x y) (S.oplus x' y') t := by
  simp only [chord_eq_smul_add_smul, S.dil_oplus, S.oplus_add_oplus₃ _ _ _ _ hS]

namespace IsMean

theorem sum_const (h : IsMean μ Ψ) (c : ℝ) : ∑ a, μ a * c = c := by rw [← sum_mul, h.total, one_mul]

theorem sum_le (h : IsMean μ Ψ) {f g : α → ℝ} (l : ∀ a, f a ≤ g a) : ∑ a, μ a * f a ≤ ∑ a, μ a * g a :=
  sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (l a) (h.nonneg a)

theorem shift_const (h : IsMean μ Ψ) (C : α → N.Flag Ω) (c : ℝ) : Ψ Ω (fun a => GaussianFoundations.Flag.shift (C a) c) = GaussianFoundations.Flag.shift (Ψ Ω C) c := by
  rw [h.shift_eq, h.sum_const]

theorem anchor (h : IsMean μ Ψ) (c : ℝ) : Ψ Ω (fun _ => GaussianFoundations.Flag.const c) = GaussianFoundations.Flag.const c := by
  rw [← shift_origin, h.shift_const, h.zero, shift_origin]

theorem inCap (h : IsMean μ Ψ) {C : α → N.Flag Ω} {l r : ℝ} (c : ∀ a, (C a ∈ Set.Icc (GaussianFoundations.Flag.const l) (GaussianFoundations.Flag.const r))) : Ψ Ω C ∈ Set.Icc (GaussianFoundations.Flag.const l) (GaussianFoundations.Flag.const r) :=
  ⟨(h.anchor l).ge.trans (h.mono fun a => (c a).1), (h.mono fun a => (c a).2).trans (h.anchor r).le⟩

theorem capped (h : IsMean μ Ψ) {C : α → N.Flag Ω} (c : ∀ a, Capped (C a)) : Capped (Ψ Ω C) := by
  obtain ⟨t, k⟩ := (Filter.eventually_all.2 fun a => (c a).eventually).exists
  exact (FiniteCoverTheory.Flags.InCap.capped (h.inCap k))

theorem call_le (h : IsMean μ Ψ) (C C' : α → N.Flag Ω) (c : ℝ) :
    GaussianFoundations.Flag.excess (Ψ Ω C') (Ψ Ω C) c ≤ ∑ a, μ a * GaussianFoundations.Flag.excess (C' a) (C a) c := by
  have l : Ψ Ω C' ⊔ Ψ Ω (fun a => GaussianFoundations.Flag.shift (C a) c) ≤ Ψ Ω fun a => C' a ⊔ GaussianFoundations.Flag.shift (C a) c :=
    sup_le (h.mono fun _ => le_sup_left) (h.mono fun _ => le_sup_right)
  simp only [FiniteCoverTheory.Flags.excess_eq_shift _ _ c, gap_eq_sup, mul_sub, sum_sub_distrib]
  rw [← h.shift_const, ← h.len_eq, ← h.len_eq]
  exact sub_le_sub_right (len_mono l) _

theorem dist_sq_le (h : IsMean μ Ψ) (C C' : α → N.Flag Ω) :
    dist (Ψ Ω C) (Ψ Ω C') ^ 2 ≤ ∑ a, μ a * dist (C a) (C' a) ^ 2 := by
  have i (T : System) (x y : T.Flag Ω) : IntegrableOn (fun s => GaussianFoundations.Flag.excess y x s + GaussianFoundations.Flag.excess x y s) (Set.Ioi 0) :=
    (integrableOn_call x y 0).add (integrableOn_call y x 0)
  simp only [FiniteCoverTheory.Flags.dist_sq_eq_calls, mul_left_comm _ (2 : ℝ), ← mul_sum]
  gcongr
  simp only [← integral_const_mul]
  rw [← integral_finsetSum _ fun a _ => (i _ _ _).const_mul _]
  refine integral_mono (i _ _ _) (integrable_finsetSum _ fun a _ => (i _ _ _).const_mul _) fun s => ?_
  simp only [mul_add, sum_add_distrib]
  exact add_le_add (h.call_le ..) (h.call_le ..)

theorem dist_le (h : IsMean μ Ψ) {C C' : α → N.Flag Ω} {r : ℝ} (l : ∀ a, dist (C a) (C' a) ≤ r) :
    dist (Ψ Ω C) (Ψ Ω C') ≤ r := by
  refine le_of_sq_le_sq ((h.dist_sq_le C C').trans ((h.sum_le fun a => ?_).trans_eq (h.sum_const _))) ?_
  · exact pow_le_pow_left₀ dist_nonneg (l a) 2
  · rw [← h.sum_const r, ← h.sum_const 0]
    exact h.sum_le fun a => dist_nonneg.trans (l a)

theorem const_chart (h : IsMean μ Ψ) {ι : Type} [Finite ι] {q : ι → Setoid Ω} (hq : IsChart q) (c : ι → ℝ) :
    Ψ Ω (fun _ => N.chart q c) = S.chart q c := by
  have := Fintype.ofFinite ι
  have a := h.le_pair (fun _ => N.chart q c) c hq
  have b := h.dist_sq_le (fun _ => N.chart q c) fun _ => 0
  rw [h.sum_const] at a b
  rw [h.zero] at b
  have e := (N.size_chart_sq hq c).trans (S.size_chart_sq hq c).symm
  simp only [FiniteCoverTheory.Flags.pair_eq, FiniteCoverTheory.Flags.norm_eq_dist, dist_self] at a e
  exact dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by linarith) (sq_nonneg _)))

theorem const_whole (h : IsMean μ Ψ) (b : ℝ) : Ψ Ω (fun _ => N.whole Ω b) = S.whole Ω b :=
  h.const_chart isChart_bot _

theorem mean_add_whole₂ (h : IsMean μ Ψ) {C : α → N.Flag Ω} {b : ℝ}
    (k : ∀ a, GaussianFoundations.Flag.pair (C a) (N.whole Ω b) + GaussianFoundations.Flag.pair (C a) (N.whole Ω (-b)) = 0) :
    Ψ Ω (fun a => (C a + N.whole Ω b)) = (Ψ Ω C + S.whole Ω b) := by
  have p (C : α → N.Flag Ω) (b) : ∑ a, μ a * GaussianFoundations.Flag.pair (C a) (N.whole Ω b) ≤ GaussianFoundations.Flag.pair (Ψ Ω C) (S.whole Ω b) :=
    h.le_pair C _ isChart_bot
  have p1 := p C (-b)
  have p2 := p (fun a => (C a + N.whole Ω b)) b
  have d := h.dist_sq_le (fun a => (C a + N.whole Ω b)) C
  have s := GaussianFoundations.Flag.le_pair_add_left (S.whole Ω b) (S.whole Ω (-b)) (Ψ Ω C)
  simp only [eq_neg_of_add_eq_zero_right (k _), mul_neg, sum_neg_distrib] at p1
  simp only [pair_add_self_right, dist_add_left_eq_norm, mul_add, sum_add_distrib, h.sum_const] at p2 d
  rw [S.whole_add_whole₂, add_neg_cancel, S.whole_zero] at s
  have e := (N.size_whole_sq (Ω := Ω) b).trans (S.size_whole_sq (Ω := Ω) b).symm
  apply eq_add_of_norm_sq_le_pair
  generalize ∑ a, μ a * GaussianFoundations.Flag.pair (C a) (N.whole Ω b) = z at p1 p2
  simp only [FiniteCoverTheory.Flags.pair_eq, FiniteCoverTheory.Flags.norm_eq_dist, dist_self, dist_comm] at p1 p2 d s e ⊢
  linarith

theorem single [DecidableEq α] (hN : N.Exact) (r : N.Hom S) (a : α) :
    IsMean (Pi.single a 1) (fun _ C => r.flag (C a) : Rule N S α) where
  nonneg b := by rw [Pi.single_apply]; positivity
  total := by simp
  mono l := r.flag_mono (l a)
  move e C := r.flag_move _ e
  zero _ _ _ := r.flag_zero
  len_eq C := by simp [Pi.single_apply]
  shift_eq C c := by simp [Pi.single_apply, r.flag_shift]
  oplus C C' := r.flag_oplus _ _ hN
  le_pair {_ _ _ _ _ q} C c hq := by simpa [Pi.single_apply, r.flag_chart hq] using r.le_pair_flag (C a) (N.chart q c)

protected theorem chord (hS : S.Exact) (h : IsMean μ Ψ) (h' : IsMean μ' Ψ') (t : unitInterval) :
    IsMean (fun a => (1 - t) * μ a + t * μ' a) (fun Ω C => chord (Ψ Ω C) (Ψ' Ω C) t : Rule N S α) := by
  have t0 := t.2.1
  have t1 := sub_nonneg.2 t.2.2
  have e (f : α → ℝ) : ∑ a, ((1 - t) * μ a + t * μ' a) * f a = (1 - t) * ∑ a, μ a * f a + t * ∑ a, μ' a * f a := by
    simp only [add_mul, sum_add_distrib, mul_sum, mul_assoc]
  exact {
    nonneg a := add_nonneg (mul_nonneg t1 (h.nonneg a)) (mul_nonneg t0 (h'.nonneg a))
    total := by simpa [h.total, h'.total] using e fun _ => 1
    mono l := chord_mono (h.mono l) (h'.mono l) t
    move f C := by simp only [h.move, h'.move, chord_eq_smul_add_smul, S.move_add₃, S.move_dil]
    zero _ _ _ := by simp [h.zero, h'.zero]
    len_eq C := by rw [len_chord, e, h.len_eq, h'.len_eq]
    shift_eq C c := by rw [h.shift_eq, h'.shift_eq, chord_shift, e]
    oplus C C' := by rw [h.oplus, h'.oplus, oplus_chord hS]
    le_pair C c hq := by
      rw [e]
      exact (add_le_add (mul_le_mul_of_nonneg_left (h.le_pair C c hq) t1)
        (mul_le_mul_of_nonneg_left (h'.le_pair C c hq) t0)).trans (pair_chord ..) }

protected theorem bar (hS : S.Exact) {κ : Type} [Fintype κ] [Nonempty κ] {Ψ : κ → Rule N S α}
    (h : ∀ j, IsMean μ (Ψ j)) : IsMean μ (fun Ω C => bar fun j => Ψ j Ω C : Rule N S α) where
  nonneg := (h (Classical.arbitrary κ)).nonneg
  total := (h (Classical.arbitrary κ)).total
  mono l := bar_rel (· ≤ ·) isClosed_le_prod (fun _ _ a _ _ b t => chord_mono a b t) fun j => (h j).mono l
  move e C := by
    simp only [(h _).move]
    exact ((Isometry.of_dist_eq (S.dist_move e)).map_bar _).symm
  zero _ _ _ := by simp [(h _).zero]
  len_eq {Ω} _ _ C := bar_rel (fun (y _ : S.Flag Ω) => GaussianFoundations.Flag.mean y = ∑ a, μ a * GaussianFoundations.Flag.mean (C a)) (y := fun _ => 0)
    (isClosed_eq (lipschitzWith_mean.continuous.comp continuous_fst) continuous_const)
    (fun _ _ a _ _ b t => by rw [len_chord, a, b]; ring) fun j => (h j).len_eq C
  shift_eq C c := by
    simp only [(h _).shift_eq]
    exact ((shift_isometry _).map_bar _).symm
  oplus {Ω Ω'} _ _ _ _ C C' := by
    simp only [(h _).oplus]
    refine (map_bar₂ (f := S.oplus) ?_ (oplus_chord hS) _ _).symm
    simp only [S.oplus_eq_map]
    exact (((S.embed_inl Ω Ω').continuous_map).comp continuous_fst).cadd
      (((S.embed_inr Ω Ω').continuous_map).comp continuous_snd)
  le_pair {Ω _} _ _ _ q C c hq :=
    bar_rel (fun (y _ : S.Flag Ω) => ∑ a, μ a * GaussianFoundations.Flag.pair (C a) (N.chart q c) ≤ GaussianFoundations.Flag.pair y (S.chart q c)) (y := fun _ => 0)
      (isClosed_le continuous_const (by simp -failIfUnchanged only [FiniteCoverTheory.Flags.pair_eq, FiniteCoverTheory.Flags.norm_eq_dist]; fun_prop))
      (fun _ _ a _ _ b t => le_trans (by nlinarith [t.2.1, t.2.2]) (pair_chord ..)) fun j => (h j).le_pair C c hq

end IsMean
end ShtukaTheory.Count
