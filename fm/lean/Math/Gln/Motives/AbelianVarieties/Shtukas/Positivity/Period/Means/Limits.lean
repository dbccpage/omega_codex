import Gln.Motives.AbelianVarieties.Shtukas.Positivity.Period.Means.FrameAverages
import Gln.Motives.AbelianVarieties.Shtukas.Positivity.Cover.RegularMarks
open scoped FiniteCoverTheory.Flags

noncomputable section
namespace ShtukaTheory.Positive.Means
open FiniteCoverTheory.Flags hiding dist_sq_eq gap_dil displ_second clip_apply₂ step_eq_top step_eq_bot inf_apply_le_add_apply gap_eq_integral d1_eq_integral len_eq_integral pair_eq_integral pair_indic Steps clamp quadrilateral d1_sq_le dist_sq_le_d1 dist_sq_eq_calls excess_add_add_le pair_supermodular dist_sq_clamp tendsto_truncation excess_map_add_independent_of_capped
open AbelianMotives.Flags MeasureTheory Filter Topology
variable [Chebotarev] [HeightAverageLaws] [StateTheory] {W : HeightedPlaceSystem} {I : Index} {m : Motive} {S : Setting W I m} {Y Y' : I → Type}
  [∀ i, AddCommGroup (Y i)] [∀ i, Finite (Y i)] [∀ i, AddCommGroup (Y' i)] [∀ i, Finite (Y' i)]
  {C : ∀ i, ℝ → S.X.Γ → W.Flag (Y i)} {C' : ∀ i, ℝ → S.X.Γ → W.Flag (Y' i)} {A : I → Set GalQ} {x' s : I → ℝ}
  {a b a' b' : I → S.X.Γ} {f : ∀ i, Y i →+ Y' i}

namespace Supp
variable (h : Supp S A x' s a b) (c : Family S C)
include h c

theorem mor (h' : Supp S A x' s a' b') (c' : Family S C') (k : ∀ (u : I → ℝ) (θ : I → S.X.Γ), S.Over θ →
    (∀ᶠ i in I.𝒰, 0 ≤ u i ∧ u i ≤ Real.exp (1 / 2)) →
    (W.generic I).Mor (fun i => C i (u i) (a i * θ i * b i)) (fun i => C' i (u i) (a' i * θ i * b' i)) f) :
    (W.generic I).Mor (FrameAverageFlag S C x' s a b) (FrameAverageFlag S C' x' s a' b') f := by
  refine (marking_mor_avg (c.marking ..) (c'.marking ..) (.of_forall h.pos) ?_).congr (h.same c) (h'.same c')
  filter_upwards [h.nearly, h'.nearly] with ω p q 
  exact (k _ _ p.1 ((p.2.and h.large.pos).mono fun i w => ⟨div_nonneg (Nat.cast_nonneg (W.char (ω i))) w.2.le,
    (div_le_iff₀ w.2).2 (Galois.mem_window.1 w.1.1).2.2.2⟩)).congr (same_placed p.2) (same_placed q.2)

theorem state {B : ℝ} (hB : 0 < B) (k : ∀ (u : I → ℝ) (θ : I → S.X.Γ), (∀ᶠ i in I.𝒰, (θ i).2 ∈ m.V.G) →
    (W.generic I).State (fun i => C i (u i) (θ i)) ∧
    (W.generic I).Mor (fun i => C i (u i) (θ i)) (fun i => W.whole (Y i) (-B)) fun _ => .id _) :
    (W.generic I).State (FrameAverageFlag S C x' s a b) := by
  refine (marking_state_avg (c.marking ..) (.of_forall h.pos) hB ?_).congr (h.same c)
  filter_upwards [h.nearly] with ω p
  have := k (fun i => W.char (ω i) / x' i) (fun i => a i * S.X.lab (ω i) * b i) (p.2.mono fun _ p => (stable_frame m).sub _ p.2)
  exact ⟨this.1.congr (same_placed p.2), this.2.congr (same_placed p.2) (.refl _)⟩

theorem rk {r : ℝ} (st : (W.generic I).State (FrameAverageFlag S C x' s a b))
    (k : ∀ (u : I → ℝ) (θ : I → S.X.Γ), (∀ᶠ i in I.𝒰, (θ i).2 ∈ m.V.G) → (W.generic I).State (fun i => C i (u i) (θ i)) ∧
    (W.generic I).rk (fun i => C i (u i) (θ i)) (fun _ => .id _) = r) :
    (W.generic I).rk (FrameAverageFlag S C x' s a b) (fun _ => .id _) = r := by
  refine (st.rk_congr (h.same c).symm _).trans (marking_rk_avg_id (c.marking ..) (.of_forall h.pos) ?_)
  filter_upwards [h.nearly] with ω p
  have := k (fun i => W.char (ω i) / x' i) (fun i => a i * S.X.lab (ω i) * b i) (p.2.mono fun _ p => (stable_frame m).sub _ p.2)
  exact ⟨this.1.congr (same_placed p.2), (this.1.rk_congr (same_placed p.2) _).symm.trans this.2⟩

theorem into {y : ∀ i, W.Flag (Y' i)} {f : ∀ i, Y' i →+ Y i} (t : I.Tame y) (l : W.Light y s)
    (k : ∀ (u : I → ℝ) (θ : I → S.X.Γ), (∀ᶠ i in I.𝒰, (θ i).2 ∈ m.V.G) → (W.generic I).Mor y (fun i => C i (u i) (θ i)) f) :
    (W.generic I).Mor y (FrameAverageFlag S C x' s a b) f := by
  refine (marking_mor_avg (marking_const t) (c.marking ..) (.of_forall h.pos) ?_).congr
    (light_avg_const l (.of_forall h.pos)) (h.same c)
  filter_upwards [h.nearly] with ω p
  exact (k _ _ (p.2.mono fun _ p => (stable_frame m).sub _ p.2)).congr (.refl _) (same_placed p.2)

theorem out {T : ∀ i, W.Flag (Y' i)} {Δ : I → ℝ} (t : I.Tame T) (l : W.Light T s) (le : ∀ᶠ i in I.𝒰, s i * I.U i ^ 3 / x' i ≤ Δ i)
    (k : ∀ᶠ ω in I.nearly fun i => windowLaw W (x' i), S.Over (fun i => S.X.lab (ω i)) →
      (∀ᶠ i in I.𝒰, W.char (ω i) ∈ Galois.window ∅ (x' i) ∧ (a i * S.X.lab (ω i) * b i).2 ∈ m.V.frame) →
      (W.fibre I ω Δ).Mor (fun i => C i (W.char (ω i) / x' i) (a i * S.X.lab (ω i) * b i)) T f) :
    (W.generic I).Mor (FrameAverageFlag S C x' s a b) T f := by
  refine (marking_mor_avg_local (c.marking ..) (marking_const t) (h.depth le) ?_).congr (h.same c)
    (light_avg_const l (.of_forall h.pos))
  filter_upwards [h.nearly, h.nearly_le k] with ω p k using (k p.1 p.2).congr (same_placed p.2) (.refl _)

end Supp

theorem frameAverageFlag_smul {u : ℝ} (p : 0 < u) {i : I} (hs : 0 < s i) :
    FrameAverageFlag S (fun i v θ => ((u : ℝ) • C i v θ)) x' s a b i = ((u : ℝ) • FrameAverageFlag S C x' (fun i => u * s i) a b i) := by
  have n : 0 ≤ (mass S i)⁻¹ := inv_nonneg.2 (integral_nonneg (m.V.unnormalised_nonneg _ _))
  simp only [FrameAverageFlag, Colours.mean, scaled]
  rw [GaussianFoundations.Flag.smul_smul _ p.le (by positivity)]
  congr 1
  · field_simp
  congr 1
  funext ω
  split_ifs
  · simp (disch := positivity) only [GaussianFoundations.Flag.smul_smul]
    congr 1
    ring
  · simp
  · rfl

theorem cutoff_oplus (i u θ) : cutoff S (fun i u θ => W.oplus (C i u θ) (C' i u θ)) i u θ =
    W.oplus (cutoff S C i u θ) (cutoff S C' i u θ) := by
  unfold cutoff
  split_ifs
  · rfl
  · simpa using System.dil_oplus (S := W.toSystem) (y := (0 : W.Flag (Y i))) (y' := (0 : W.Flag (Y' i))) 0

theorem Family.oplus (c : Family S C) (c' : Family S C') : Family S fun i u θ => W.oplus (C i u θ) (C' i u θ) :=
  ⟨fun i u => by
    rw [funext (cutoff_oplus i u), ← inf_idem (lev S i)]
    exact ((c.simple i u).pair (c'.simple i u)).comp fun z => W.oplus z.1 z.2,
   fun u z => Index.Tame.oplus (S := fun _ => W.toSystem) (c.tame u z) (c'.tame u z)⟩

theorem Supp.oplus (h : Supp S A x' s a b) (c : Family S C) (c' : Family S C') :
    (W.generic I).Same (FrameAverageFlag S (fun i u θ => W.oplus (C i u θ) (C' i u θ)) x' s a b)
      fun i => W.oplus (FrameAverageFlag S C x' s a b i) (FrameAverageFlag S C' x' s a b i) := by
  refine (h.same (c.oplus c')).symm.trans (.trans (.of_eq (.of_forall fun i => ?_)) ((h.same c).oplus (h.same c')))
  exact (congrArg _ (funext fun _ => cutoff_oplus ..)).trans (avg_oplus (c.visible ..) (c'.visible ..))

theorem Family.scaled_same (c : Family S C) (u : I → ℝ) (z : I → S.X.Γ) : ∃ t : ℝ,
    (W.generic I).Same (fun i => ((t : ℝ) • C i (u i) (z i))) (fun i => scaled S C i (u i) (z i)) ∧
      (t = 0 ∨ ∀ᶠ i in I.𝒰, (z i).2 ∈ m.V.G) := by
  rcases I.𝒰.em fun i => (z i).2 ∈ m.V.frame with f | f
  swap
  · exact ⟨0, .of_eq (f.mono fun _ f => by simp [scaled, f]), .inl rfl⟩
  obtain ⟨r, p, e⟩ := (m.small I).frames.exists_haar (m.small I)
  have t : Tendsto (fun i => (mass S i)⁻¹) I.𝒰 (𝓝 (r / 2)⁻¹) :=
    ((m.small I).frames.tendsto_integral_raw (m.small I) (supp_one S (s := 1) fun _ => one_pos).large e).inv₀ (half_pos p).ne'
  refine ⟨(r / 2)⁻¹, .of_dist fun ε hε => ?_, .inr (f.mono fun _ => (stable_frame m).sub _)⟩
  obtain ⟨B, n⟩ := Index.Tame.normed (S := fun _ => W.toSystem) (c.tame u z)
  filter_upwards [f, n, t.eventually_const_le (inv_pos.2 (half_pos p)),
    ((t.const_sub (r / 2)⁻¹).abs.mul_const B).eventually_le_const (u := ε) (by simpa)] with i f n q l
  rw [scaled, if_pos f, dist_dil_self (by positivity) q]
  exact (mul_le_mul_of_nonneg_left n (abs_nonneg _)).trans (by rw [← mul_assoc]; gcongr)

variable (S C) in
def Close : Prop := ∀ (u u' : I → ℝ) (γ γ' : I → S.X.G) (σ : I → GalQ),
  (∀ᶠ i in I.𝒰, σ i ∈ m.V.G) → (∀ᶠ i in I.𝒰, |u i - u' i| + dist (γ i) (γ' i) ≤ Real.exp (-3 * I.U i)) →
  (W.generic I).Same (fun i => C i (u i) (γ i, σ i)) fun i => C i (u' i) (γ' i, σ i)

theorem fit_mul_of_tendsto_one {ν : I → ℝ} (h : S.Fit x' s a b) (p : ∀ i, 0 < ν i) (t : Tendsto ν I.𝒰 (𝓝 1)) : S.Fit (ν * x') (ν * s) a b :=
  have z : I.HasSize ν 0 := ⟨.of_forall p, (t.log one_ne_zero).div_atTop I.tendsto⟩
  ⟨h.size.imp fun c k => ⟨k.1, zero_add c ▸ z.mul k.2⟩, fun i => mul_pos (p i) (h.pos i), h.left, h.right⟩

theorem Family.stretch (c : Family S C) (ν : I → ℝ) : Family S fun i u => C i (u / ν i) :=
  ⟨fun i _ => c.simple i _, fun u => c.tame (u / ν)⟩

theorem Family.same_stretch (c : Family S C) (d : Close S C) {ν : I → ℝ} (h : S.Fit x' s a b) (p : ∀ i, 0 < ν i)
    (t : Tendsto ν I.𝒰 (𝓝 1)) :
    (W.generic I).Same (FrameAverageFlag S (fun i u => C i (u / ν i)) x' s a b) (FrameAverageFlag S C (ν * x') (ν * s) a b) := by
  rcases I.𝒰.em fun i => 1 ≤ ν i with l | l
  · refine (Fibre.Same.of_eq ?_).trans (((c.regular three_pos d).same_window S.cover.toMeans (support_frame_of_fit h).large.tendsto h.pos
      (fun i => le_max_right (ν i) 1) (by simpa using t.max (tendsto_const_nhds (x := 1))) a b).symm.trans (.of_eq ?_)) <;>
    exact l.mono fun i l => by simp only [max_eq_left l]; rfl
  have r := (c.stretch ν).regular four_pos fun u u' γ γ' σ g k => d (u / ν) (u' / ν) γ γ' σ g <| by
    filter_upwards [k, t.eventually_const_le one_half_lt_one] with i k n
    rw [Pi.div_apply, Pi.div_apply, ← sub_div, abs_div, abs_of_pos (p i), show -3 * I.U i = I.U i + -4 * I.U i by ring, Real.exp_add]
    have : 2 ≤ Real.exp (I.U i) := by linarith [Real.add_one_le_exp (I.U i), I.one_le i]
    linarith [div_le_div_of_nonneg_left (abs_nonneg (u i - u' i)) one_half_pos n, dist_nonneg (x := γ i) (y := γ' i),
      mul_le_mul_of_nonneg_right this (Real.exp_pos (-4 * I.U i)).le]
  have h := fit_mul_of_tendsto_one h p t
  refine (Fibre.Same.of_eq ?_).trans ((r.same_window S.cover.toMeans (support_frame_of_fit h).large.tendsto h.pos
    (fun i => le_max_right (ν i)⁻¹ 1) (by simpa using (t.inv₀ one_ne_zero).max (tendsto_const_nhds (x := 1))) a b).trans (.of_eq ?_)) <;>
  exact l.mono fun i l => by
    simp only [max_eq_left ((one_le_inv₀ (p i)).2 (le_of_not_ge l)), FrameAverageFlag, scaled, Pi.mul_apply, inv_mul_cancel_left₀ (p i).ne',
      div_inv_eq_mul, mul_div_cancel_right₀ _ (p i).ne']

theorem Family.loc (c : Family S C) (c' : Family S C') (d : Close S C) (d' : Close S C') (h : S.X.Local S.K S.p) {Δ : I → ℝ}
    (l : ∀ (u : I → ℝ) (z : I → S.X.Γ), W.Light (fun i => C i (u i) (z i)) fun i => Δ i / I.U i ^ 10)
    (l' : ∀ (u : I → ℝ) (z : I → S.X.Γ), W.Light (fun i => C' i (u i) (z i)) fun i => Δ i / I.U i ^ 10)
    (hs : ∀ i, 0 < s i) (hΔ : ∀ i, 0 < Δ i) (sz : I.HasSize (s / Δ) (S.a / 2)) :
    ∀ᶠ ω in I.nearly fun _ => W.above S.p, ∀ f : ∀ i, Y i →+ Y' i,
      (∀ (u : I → ℝ) (θ : I → S.X.Γ), (∀ᶠ i in I.𝒰, (θ i).2 ∈ m.V.G) →
        (W.fibre I ω Δ).Mor (fun i => C i (u i) (θ i)) (fun i => C' i (u i) (θ i)) f) →
      ∃ (ν : I → ℝ) (b : I → S.X.Γ), (∀ i, 1 ≤ ν i) ∧ Tendsto ν I.𝒰 (𝓝 1) ∧ Tendsto b I.𝒰 (𝓝 1) ∧
        (W.fibre I ω 0).Mor (FrameAverageFlag S C (fun i => ν i * S.x i) (ν * s) 1 b) (FrameAverageFlag S C' (fun i => ν i * S.x i) (ν * s) 1 b) f := by
  refine (h ((c.oplus c').regular three_pos fun u u' γ γ' σ g k => (d u u' γ γ' σ g k).oplus (d' u u' γ γ' σ g k))
    (fun u z => ?_) S.size_x (by linarith [S.large, S.cover.one_le]) hs hΔ sz).mono fun ω k f mor => ?_
  · obtain ⟨t, e, -⟩ := (c.oplus c').scaled_same u z
    exact ((((l u z).oplus (l' u z)).dil t).congr e).heightLE
  obtain ⟨ν, γ, one, tν, t, k⟩ := k (fun i => shear (f i)) fun u z => by
    obtain ⟨t, e, g⟩ := (c.oplus c').scaled_same u z
    have e := (W.generic_finer (W.fibre I ω Δ)).same e
    refine (e.symm.move _).trans (.trans ?_ e)
    simp only [System.move_dil]
    rcases g with rfl | g
    exacts [.of_eq (.of_forall (by simp)), Fibre.Same.smul (mor u z g) t]
  have t : Tendsto γ⁻¹ I.𝒰 (𝓝 1) := inv_one (G := S.X.Γ) ▸ t.inv
  have o : S.Over γ⁻¹ := t.eventually ((S.F.sees.1.prod m.V.isOpen_G).mem_nhds ⟨one_mem S.F.H, one_mem m.V.G⟩)
  have e := (W.generic_finer (W.fibre I ω 0)).same ((support_frame_of_fit
    (fit_mul_of_tendsto_one (ν := ν) (x' := fun i => S.x i) (s := s) (a := 1) (b := γ⁻¹) { compatible_one₂ S hs with right := o } (fun i => one_pos.trans_le (one i)) tν)).oplus c c')
  refine ⟨ν, γ⁻¹, one, tν, t, (e.symm.move _).trans (.trans ?_ e)⟩
  unfold FrameAverageFlag
  simpa only [Colours.graph, one_mul, Pi.one_apply, Pi.inv_apply, Pi.mul_apply] using k

end ShtukaTheory.Positive.Means
