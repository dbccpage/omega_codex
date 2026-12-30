import Gln.GaussianModel.MaassForms.Variety.Axiomatic.Limits.HullMonotonicity

namespace Maass.Varieties.Printed.Limits
open GaussianFoundations GaussianFoundations.Galois Filter Topology
open Fintype (card)
noncomputable section
set_option linter.unusedSectionVars false

variable {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] [∀ n, Complete (Ω n)] {ι : Type} [Fintype ι] [Nonempty ι] {𝓕 : Varieties Ω ι} [DecidableEq ι]
  {N : ∀ n, Sys (Ω n)} {a : ι → ℝ} {s : Finset ι} {ε Λ : ℝ}

open Stable

namespace Boxes
variable (F G : Boxes 𝓕)

def stable (s : Finset ι) (N : ∀ n, Sys (Ω n)) (Λ : ℝ) : ℝ := ⨅ P : Pad F, 𝓕.hullIn (P.sys * N) (P.unit s) Λ

instance : Nonempty (Pad F) := nonempty_of_neBot (F.late ∅)

theorem stable_le (P : Pad F) (s) (x : 𝓕.Over N) (l : 0 ≤ Λ) : F.stable s N Λ ≤ 𝓕.hullIn (P.sys * N) (P.unit s) Λ :=
  ciInf_le ⟨0, Set.forall_mem_range.2 fun P => hullIn_nonneg (P.over.mul x) (P.unit_pos s) l⟩ P

theorem eventually_hullIn_lt (s) (x : 𝓕.Over N) (l : 0 ≤ Λ) {b} (lt : F.stable s N Λ < b) : ∃ δ : ι → ℝ, (∀ i, 0 < δ i) ∧
    ∀ Z, 𝓕.Rational Z → (∀ i ∈ s, 𝓕.deg Z i ≤ δ i) → ∀ᶠ Q in F.late s, 𝓕.hullIn (Q.sys * (Z * N)) (Q.unit s) Λ < b := by
  obtain ⟨P, lt⟩ := exists_lt_of_ciInf_lt lt
  obtain ⟨ε, e, lt⟩ := exists_pos_mul_lt (sub_pos.2 lt) Λ
  obtain ⟨δ, d, h⟩ := lemma_16_1 P s e
  exact ⟨_, fun i => mul_pos d (P.pos i), fun Z z le => (h Z z le).mono fun Q h => by rw [← mul_assoc]; linarith [h.hullIn_le x l]⟩

theorem tendsto_stable (s) (x : 𝓕.Over N) (l : 0 ≤ Λ) : Tendsto (fun P : Pad F => 𝓕.hullIn (P.sys * N) (P.unit s) Λ) (F.late s) (𝓝 (F.stable s N Λ)) :=
  tendsto_order.2 ⟨fun _ lt => .of_forall fun P => lt.trans_le (F.stable_le P s x l), fun _ lt =>
    let ⟨_, d, h⟩ := F.eventually_hullIn_lt s x l lt; by simpa using h 1 .one fun i _ => by simp [(d i).le]⟩

theorem exists_rational_eventually_of_absorbs {F : Boxes 𝓕} {p : Pad F → Prop} (h : ∀ᶠ P in F.late .univ, p P) :
    ∃ X, 𝓕.Rational X ∧ ∀ᶠ η in 𝓝 (0 : ℝ), ∀ (e : 0 < η) (O : Base F), O.Absorbs X → p ⟨O, fun _ => η, fun _ => e⟩ :=
  let ⟨X, x, h⟩ := eventually_iff_forall_pad_absorbs.1 h
  ⟨X, x, (Tendsto.eventually (f := fun (η : ℝ) _ => η) (tendsto_pi.2 fun _ => by simp only [Finset.mem_univ, ite_true]; exact tendsto_id) h).mono
    fun η h e O => h ⟨O, fun _ => η, fun _ => e⟩ rfl⟩

theorem tendsto_mult {O : Base G} (h : O.Absorbs (F.cube 1)) (p : ∀ i, 0 < a i) (l : 0 ≤ Λ) :
    Tendsto (fun m : ℕ => 𝓕.hullIn (O.sys * G.cube (1 / (m + 1)) * F.sys a) O.κ Λ) atTop (𝓝 (min (∏ i, a i) Λ)) := by
  have v := F.box (a := a) fun i => (p i).le
  obtain ⟨j, c⟩ := F.exists_covers (a := a) fun i => (p i).le
  have t := tendsto_finsetProd .univ fun i _ => (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).add_const (a i)
  simp only [zero_add] at t
  have hi := t.min (tendsto_const_nhds (x := Λ))
  have lo := hi.add (t.const_sub (∏ i, a i))
  rw [sub_self, add_zero] at lo
  refine lo.squeeze hi (fun m => ?_) fun m => ?_
  all_goals
    have e : (0 : ℝ) < 1 / (m + 1) := by positivity
    have ab := ((h j).covers c (F.over a)).absorbed_pad fun _ => e.le
    have pad := O.isPad fun _ => e
    have x := (pad.box.mul v).even
    have q := Finset.prod_nonneg (s := .univ) fun i _ => (add_pos e (p i)).le
  · have h₁ := le_hullIn_mul pad v p (.of_forall fun _ => rfl) x ab
    have h₂ := hullIn_le_add x.over O.pos (le_min q l) (min_le_left ..)
    have h₃ := hullIn_mono x.over O.pos (le_min q l) (min_le_right ..)
    simp only [Pi.mul_def, Pi.add_apply] at h₁ h₂ h₃ ⊢
    linarith
  · exact le_min (((hullIn_mono x.over O.pos l (le_max_left ..)).trans_eq (ab.even O.pos x (le_max_right ..))).trans (hullIn_le x.over O.pos q))
      (hullIn_le x.over O.pos l)

theorem slow_base {O : Base G} (h : O.Absorbs (F.cube 1)) :
    ∀ᶠ k in 𝓕.slow, ∃ B : Base F, B.κ = O.κ ∧ B.sys = fun n => O.sys n * G.cube (1 / (k n + 1)) n := by
  obtain ⟨s, c, d⟩ := TopologicalSpace.exists_countable_dense (ι → ℝ)
  have e (m : ℕ) : (0 : ι → ℝ) ≤ fun _ => (1 / (m + 1) : ℝ) := fun _ => by dsimp; positivity
  filter_upwards [box_diag (b := 0) (.of_forall fun m => O.box (e m)) fun _ => tendsto_one_div_add_atTop_nhds_zero_nat,
    (eventually_countable_ball c).2 fun a _ => eventually_imp_distrib_left.2 fun p : ∀ i, 0 < a i => eventually_countable_forall.2 fun Λ : ℚ =>
      Stable.tendsto_diag (fun m => tendsto_hullIn ((O.over fun _ => 1 / (m + 1)).mul (F.over a)) O.pos (abs_nonneg (Λ : ℝ)))
        (F.tendsto_mult (Λ := |(Λ : ℝ)|) G h p (abs_nonneg _))] with k b t
  have o := b.even.over
  refine ⟨⟨_, _, O.pos, b.even, fun {a Λ} p l => mult_of_dense d o O.pos l (fun a m p => ?_) p⟩, rfl, rfl⟩
  rw [← abs_of_nonneg l]
  exact congrFun (Rat.denseRange_cast.equalizer ((continuousOn_hullIn (o.mul (F.over a)) O.pos).comp_continuous continuous_abs abs_nonneg)
    (continuous_const.min continuous_abs) (funext fun Λ => 𝓕.lim_eq (t a m p Λ))) Λ

theorem stable_le_mul (x : 𝓕.Over N) (l : 0 ≤ Λ) (p : ∀ i, 0 < a i) : F.stable .univ N Λ ≤ G.stable .univ (F.sys a * N) Λ := by
  refine le_of_forall_gt_imp_ge_of_dense fun b lt => ?_
  have y := (F.over a).mul x
  obtain ⟨X, r, h⟩ := exists_rational_eventually_of_absorbs ((G.tendsto_stable _ y l).eventually_lt_const lt)
  obtain ⟨O, o⟩ := G.exists_base (r.mul (F.rational_cube zero_le_one))
  simp only [Pad.unit_univ] at h
  obtain ⟨k, ⟨B, e, e'⟩, le⟩ := ((F.slow_base G (o.right r.over (F.over _))).and (slow_of_eventually ((tendsto_one_div_add_atTop_nhds_zero_nat.eventually h).mono
    fun m h => (tendsto_hullIn ((O.over _).mul y) O.pos l).eventually_le_const (h (by positivity) O (o.left r.over (F.over _)))))).exists
  refine (F.stable_le ⟨B, a, p⟩ _ x l).trans (le_of_tendsto (tendsto_hullIn ((B.over a).mul x) (Pad.unit_pos _ _) l) ?_)
  simpa [e, e', mul_assoc] using le

theorem proposition_16_2_7 (x : 𝓕.Over N) (l : 0 ≤ Λ) : F.stable .univ N Λ = G.stable .univ N Λ := by
  suffices ∀ F G : Boxes 𝓕, F.stable .univ N Λ ≤ G.stable .univ N Λ from (this ..).antisymm (this ..)
  refine fun F G => le_of_forall_gt fun b lt => ?_
  obtain ⟨a, p, h⟩ := G.eventually_hullIn_lt _ x l lt
  have v := F.even (a := a) fun i => (p i).le
  obtain ⟨Q, h⟩ := (h _ v.rational (by simp [v.deg_eq])).exists
  exact ((F.stable_le_mul G x l p).trans (G.stable_le Q _ (v.over.mul x) l)).trans_lt h

theorem stable_eq (s) (x : 𝓕.Over N) (l : 0 ≤ Λ) : F.stable s N Λ = 𝓕.hullOver s N Λ := by
  refine le_antisymm (ge_of_tendsto' (tendsto_hullOver s x l) fun T => Degree.le_of_small (fun ε => 𝓕.hullIn (T.sys * N) (T.unit s) Λ + ε * Λ) fun ε e => ?_)
    (le_ciInf fun P => (P.base.isPad P.pos).hullOver_le s x l)
  obtain ⟨δ, d, h⟩ := exists_corankDominated 𝓕 e
  have widths (i) : ∀ᶠ Q in F.late s, (i ∈ s → Q.width i ≤ δ * T.width i) ∧ (i ∉ s → T.width i ≤ δ * Q.width i) := by
    have t := Limits.tendsto_width (F := F) s i
    split at t
    · exact (t.eventually_le_const (mul_pos d (T.width_pos i))).mono (by tauto)
    · exact ((t.const_mul_atTop d).eventually_ge_atTop (T.width i)).mono (by tauto)
  obtain ⟨Q, ab, w⟩ := ((eventually_base_absorbs s T.rational).and (eventually_all.2 widths)).exists
  have := h s T.isPad (Q.base.isPad Q.pos) .one (by simpa using ab.takes.absorbed_pad fun i => (Q.pos i).le)
    (fun i m => ⟨(w i).1 m, by simpa using (mul_pos d (T.width_pos i)).le⟩) fun i m => ⟨(w i).2 m, by simpa using (mul_pos d (Q.pos i)).le⟩
  rw [mul_one] at this
  exact (F.stable_le Q s x l).trans (this.hullIn_le x l)

end Boxes

end
end Maass.Varieties.Printed.Limits
