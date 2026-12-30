import Gln.Motives.AbelianVarieties.Shtukas.Model.FreeSpace
import Gln.GaussianModel.Foundations.Motives.Reductions.Reductions
import Gln.GaussianModel.FiniteCovers.Algebraicity.NeutralBundle.EmbeddingsProducts

noncomputable section
namespace ShtukaTheory.Layer
open GaussianFoundations GaussianFoundations.Motives GaussianFoundations.Places GaussianFoundations.Sheaf Lin.Sub Set

theorem cov_le {f g h : ℝ → ℝ} (af : Antitone f) (ag : Antitone g) (ah : Antitone h) (e : ∀ x, h x = f x * g x)
    (m : ∀ x, f x ∈ Icc 0 1) {b : ℝ} (p : 0 < b) :
    |(b + b) * (∫ x in 0..b + b, h x) - (∫ x in 0..b + b, f x) * ∫ x in 0..b + b, g x| ≤
      (b + b) * (2 * (∫ x in 0..b, g x) - ∫ x in 0..b + b, g x) := by
  have lin {s t : ℝ} (l : s ≤ t) (α β γ δ : ℝ) (k : ∀ x ∈ Icc s t, 0 ≤ α * h x + β * f x + γ * g x + δ) :
      0 ≤ α * (∫ x in s..t, h x) + β * (∫ x in s..t, f x) + γ * (∫ x in s..t, g x) + (t - s) * δ := by
    have i {u : ℝ → ℝ} (a : Antitone u) (c : ℝ) : IntervalIntegrable (fun x => c * u x) MeasureTheory.volume s t :=
      a.intervalIntegrable.const_mul c
    have := intervalIntegral.integral_nonneg (μ := MeasureTheory.volume) l k
    rwa [intervalIntegral.integral_add (((i ah α).add (i af β)).add (i ag γ)) intervalIntegrable_const,
      intervalIntegral.integral_add ((i ah α).add (i af β)) (i ag γ), intervalIntegral.integral_add (i ah α) (i af β),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, smul_eq_mul] at this
  have add {u : ℝ → ℝ} (a : Antitone u) : ∫ x in 0..b + b, u x = (∫ x in 0..b, u x) + ∫ x in b..b + b, u x :=
    (intervalIntegral.integral_add_adjacent_intervals a.intervalIntegrable a.intervalIntegrable).symm
  have l : b ≤ b + b := by linarith
  obtain ⟨μ, hμ⟩ : ∃ μ, ∫ x in 0..b + b, f x = (b + b) * μ := ⟨_, (mul_div_cancel₀ _ (by positivity)).symm⟩
  have m₀ : 0 ≤ μ := by
    have := lin (p.le.trans l) 0 1 0 0 fun x _ => by linarith [(m x).1]
    rw [hμ] at this; nlinarith
  have m₁ : μ ≤ 1 := by
    have := lin (p.le.trans l) 0 (-1) 0 1 fun x _ => by linarith [(m x).2]
    rw [hμ] at this; nlinarith
  have u (x) : 0 ≤ 1 - (f x - μ) := by linarith [(m x).2]
  have w (x) : 0 ≤ 1 + (f x - μ) := by linarith [(m x).1]
  have a₁ := lin p.le (-1) (g b) (1 + μ) (-(1 + μ) * g b) fun x k => by
    rw [e]; linarith [mul_nonneg (u x) (sub_nonneg.2 (ag k.2))]
  have a₂ := lin p.le 1 (-g b) (1 - μ) (-(1 - μ) * g b) fun x k => by
    rw [e]; linarith [mul_nonneg (w x) (sub_nonneg.2 (ag k.2))]
  have a₃ := lin l (-1) (g b) (μ - 1) ((1 - μ) * g b) fun x k => by
    rw [e]; linarith [mul_nonneg (w x) (sub_nonneg.2 (ag k.1))]
  have a₄ := lin l 1 (-g b) (-1 - μ) ((1 + μ) * g b) fun x k => by
    rw [e]; linarith [mul_nonneg (u x) (sub_nonneg.2 (ag k.1))]
  have c := congrArg (g b * ·) ((add af).symm.trans hμ)
  rw [hμ, mul_assoc, ← mul_sub, abs_mul, abs_of_pos (by positivity : 0 < b + b), add ah, add ag]
  refine mul_le_mul_of_nonneg_left (abs_le.2 ⟨?_, ?_⟩) (by positivity) <;> linarith

variable {L : Lin} [World L] [Sheaves L] [Places L] {v : L.Place} {a b : ℝ} {S : Set Site} {V : L.Div}

theorem lower_half (p : 0 < b) : IsLayer (b + b) 0 b := .lower p (by linarith)

variable (v a V S) in
def Im : Set ((Loc v a).Sub Unit) := closure {Z | ∃ F : L.Sheaf Unit, Lies S F ∧ ideal V ≤ F ∧ imAt v a F = Z}

variable (r : RegularPlace v)
include r

theorem eval_mem (p : 0 < a) (o : HasOrder v V a) {α : Type*} (u : Site ↪ Site) (l : range u ⊆ S) (f : α → L.Sub Unit) (q : Formula α) :
    q.eval (fun i => redAt v a (TestsBoundedBy.move u (f i))) ∈ Im v a S V := by
  induction q with
  | var i =>
    refine Integers.isBundle_induction (p := fun X => redAt v a (TestsBoundedBy.move u X) ∈ Im v a S V) (f i)
      (isClosed_closure.preimage ((redAt v a).continuous.comp (TestsBoundedBy.move u).continuous)) fun X x => subset_closure
      ⟨sheaf (TestsBoundedBy.move u X) ⊔ ideal V, (Lies S).sup (Lies.mono (lies_sheaf (FiniteCoverTheory.DivisibilityMarkings.Host.on_range u X)) l) (lies_ideal V),
        le_sup_right, ?_⟩
    obtain ⟨g, e⟩ := TestsBoundedBy.exists_move_eq u X
    rw [imAt_sup, r.imAt_ideal p o, twistAt_eq_bot p le_rfl, sup_bot_eq, imAt_sheaf _ _ (by rw [e]; exact Invariant.bdl_perm g x)]
  | inf q q' h k =>
    refine map_mem_closure₂ (f := (· ⊓ ·)) continuous_inf h k ?_
    rintro _ ⟨F, s, i, rfl⟩ _ ⟨G, t, j, rfl⟩
    exact ⟨F ⊓ G, (Lies S).inf s t, le_inf i j, r.imAt_inf p o le_rfl F ((pow_unit _).trans_le j)⟩
  | sup q q' h k =>
    refine map_mem_closure₂ (f := (· ⊔ ·)) continuous_sup h k ?_
    rintro _ ⟨F, s, i, rfl⟩ _ ⟨G, t, j, rfl⟩
    exact ⟨F ⊔ G, (Lies S).sup s t, i.trans le_sup_left, imAt_sup F G⟩

theorem rk_inf_mul (p : 0 < b) {U E} (u : U ∈ Im v (b + b) S V) (e : E ∈ Im v (b + b) Sᶜ V) :
    |rk (U ⊓ E) - rk U * rk E| ≤ rk E - rk (layerAt v (lower_half p) E) := by
  rw [← sub_nonneg, ← mem_Ici, ← closure_Ici]
  refine map_mem_closure₂ (f := fun U E => rk E - rk (layerAt v (lower_half p) E) - |rk (U ⊓ E) - rk U * rk E|) (by fun_prop) u e ?_
  rintro _ ⟨F, s, -, rfl⟩ _ ⟨G, t, -, rfl⟩
  have P : 0 < b + b := by positivity
  have k {a : ℝ} (p : 0 < a) (F : L.Sheaf Unit) : ∫ x in 0..a, tail F v x = a * (1 - rk (imAt v a F)) := by
    rw [intervalIntegral.integral_of_le p.le, mul_sub, r.rk_imAt p, lenTo_eq F v p.le]; simp
  have c := cov_le (antitone_tail F v) (antitone_tail G v) (antitone_tail (F ⊔ G) v) (tail_sup (Lies.apart_compl s t) v)
    (fun x => ⟨tail_nonneg .., tail_le_one ..⟩) p
  rw [k P, k P, k P, k p, imAt_sup] at c
  rw [mem_Ici, sub_nonneg, r.layerAt_imAt]
  refine le_of_mul_le_mul_left ?_ (mul_pos P P)
  rw [← abs_of_pos (mul_pos P P), ← abs_mul, abs_of_pos (mul_pos P P), eq_sub_of_add_eq' (rk_sup_add_inf (imAt v (b + b) F) _)]
  convert c using 1
  · congr 1; ring
  · ring

end ShtukaTheory.Layer
