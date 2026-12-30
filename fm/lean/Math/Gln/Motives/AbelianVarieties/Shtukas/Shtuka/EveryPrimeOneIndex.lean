import Gln.Motives.AbelianVarieties.Shtukas.Scaling.Defs
import Gln.Motives.AbelianVarieties.Shtukas.Average.Defs
import Gln.Motives.AbelianVarieties.Shtukas.Chart.Product
import Gln.Motives.AbelianVarieties.Shtukas.Basic.Measure
import Gln.Motives.AbelianVarieties.Shtukas.Galois.Frobenius
open scoped FiniteCoverTheory.Flags

noncomputable section
namespace ShtukaTheory.Shtuka.EveryPrime₂
open FiniteCoverTheory.Flags hiding dist_sq_eq gap_dil displ_second clip_apply₂ step_eq_top step_eq_bot inf_apply_le_add_apply gap_eq_integral d1_eq_integral len_eq_integral pair_eq_integral pair_indic Steps clamp quadrilateral d1_sq_le dist_sq_le_d1 dist_sq_eq_calls excess_add_add_le pair_supermodular dist_sq_clamp tendsto_truncation excess_map_add_independent_of_capped
open AbelianMotives.Flags MeasureTheory Filter Topology Real Scaling

variable {W : HeightedPlaceSystem} {Ω : Type} {K : Level} {w : Weight} {C C' : AlgebraicPrime → W.Flag Ω} {B M s : ℝ} {p κ : ℕ}

theorem horizontal_eq (σ : GalQ) : horizontal W w C s σ = W.avg (w.translate σ) s fun v => C (σ⁻¹ • v) := rfl

theorem sees_smul {α : Type*} {f : AlgebraicPrime → α} (h : K.Sees f) (σ : GalQ) : K.Sees fun v : AlgebraicPrime => f (σ • v) := by
  intro g hg v
  have := h _ (K.H.isNormal'.conj_mem g hg σ) (σ • v)
  simpa [mul_smul] using this

theorem sees_loc {α : Type*} {f : AlgebraicPrime → α} (h : K.Sees f) : AlgebraicPrime.LocConst f := ⟨K.H.toOpenSubgroup, h⟩

abbrev Avoids (W : HeightedPlaceSystem) (K : Level) (p : ℕ) (M : ℝ) (w : Weight) : Prop :=
  Marks W K p M 0 w fun _ => (0 : W.Flag Unit)

structure Capped (K : Level) (B : ℝ) (C : AlgebraicPrime → W.Flag Ω) : Prop where
  sees : K.Sees C
  height (v) : W.height (C v) = 0
  cap (v) : C v ∈ Set.Icc (GaussianFoundations.Flag.const (-B)) (GaussianFoundations.Flag.const B)

def rescale (B : ℝ) (g : GalQ) (C : AlgebraicPrime → W.Flag Ω) (v : AlgebraicPrime) : W.Flag Ω := (((2 * B)⁻¹ : ℝ) • GaussianFoundations.Flag.shift (C (g • v)) (-B))

variable [HeightAverageLaws] [Finite Ω] [Nonempty Ω]

theorem marks_rescale (a : Avoids W K p M w) (hB : 0 < B) (h : Capped K B C) (g : GalQ) :
    Marks W K p M 0 (w.translate g⁻¹) (rescale B g C) where
  two := a.two
  cost := a.cost
  good := a.good
  log_le := a.log_le
  sees_d := sees_smul a.sees_d _
  sees k hk v := congrArg (fun y : W.Flag Ω => (((2 * B)⁻¹ : ℝ) • GaussianFoundations.Flag.shift y (-B) : W.Flag Ω)) (sees_smul h.sees g k hk v)
  supp := a.supp.imp fun A e => ⟨fun v hv => e.1 _ hv, e.2⟩
  cap v := by
    have := FiniteCoverTheory.Flags.InCap.dil (FiniteCoverTheory.Flags.InCap.shift (h.cap (g • v)) (-B)) (t := (2 * B)⁻¹) (by positivity)
    rwa [show (2 * B)⁻¹ * (-B + -B) = -1 by field_simp; ring, add_neg_cancel, mul_zero] at this
  height v := by rw [rescale, W.height_dil, W.height_shift, h.height]; simp

theorem horizontal_rescale (hB : 0 < B) (hs : 0 < s) (h : K.Sees C) (g τ : GalQ) :
    horizontal W (w.translate g⁻¹) (rescale B g C) (s * (2 * B)) τ =
      (((2 * B)⁻¹ : ℝ) • GaussianFoundations.Flag.shift (horizontal W w C s (τ * g⁻¹)) (-B)) := by
  have e : horizontal W (w.translate g⁻¹) (rescale B g C) (s * (2 * B)) τ = W.avg (w.translate (τ * g⁻¹)) (s * (2 * B))
      fun v => (((2 * B)⁻¹ : ℝ) • GaussianFoundations.Flag.shift (C ((τ * g⁻¹)⁻¹ • v)) (-B)) := by
    simp [horizontal, mean, Preworld.avg, rescale, mul_smul]
  rw [e, W.avg_dil _ (by positivity) (by positivity), show (2 * B)⁻¹ * (s * (2 * B)) = s by field_simp,
    W.avg_shift hs (sees_loc (sees_smul h _)).marks (.const _), horizontal_eq]
  simp

theorem len_horizontal (hs : 0 < s) (h : K.Sees C) (σ : GalQ) :
    GaussianFoundations.Flag.mean (horizontal W w C s σ) = ∫ v, GaussianFoundations.Flag.mean (C v) ∂w.law := by
  rw [horizontal_eq, W.len_avg hs (sees_loc (sees_smul h _)).marks,
    ← (w.law_translate σ).integral_comp (measurableEmbedding_const_smul σ)]
  simp

theorem continuous_horizontal (h : K.Sees C) (σ : GalQ) : Continuous fun u => horizontal W w C (exp u) σ := by
  obtain ⟨S, hS⟩ := w.simple.supp
  obtain ⟨b, hb⟩ := (((sees_loc h).map fun y : W.Flag Ω => ‖y‖).finite_image S).bddAbove
  refine (LipschitzWith.of_dist_le' (K := 2 * b) fun u u' => ?_).continuous
  have := W.dist_avg_scale (w := w.translate σ) (B := b) (exp_pos u) (exp_pos u') (sees_loc (sees_smul h σ⁻¹)).marks
    fun v hv => hb ⟨σ⁻¹ • v, by_contra fun n => hv (hS _ n), rfl⟩
  rwa [← exp_sub, log_exp, abs_sub_comm] at this

omit [HeightAverageLaws] in
theorem continuous_pair_flag {T : System} (f : W.toSystem.Hom T) {y z : ℝ → W.Flag Ω} (hy : Continuous y)
    (hz : Continuous z) : Continuous fun u => GaussianFoundations.Flag.pair (f.flag (y u)) (f.flag (z u)) := by
  have : Continuous (f.flag : W.Flag Ω → _) := (LipschitzWith.mk_one f.dist_flag_le).continuous
  simp -failIfUnchanged only [FiniteCoverTheory.Flags.pair_eq, FiniteCoverTheory.Flags.norm_eq_dist]
  fun_prop

structure Periodic (W : HeightedPlaceSystem) (p : ℕ) (m e : ℝ) (G : W.Place → ℝ → ℝ → ℝ) : Prop where
  continuous (ω) : Continuous (G ω 0)
  period {ω ω'} (t t' : ℝ) : W.char ω = p → W.char ω' = p →
    ∫ u in t..t + log p, G ω 0 u = ∫ u in t'..t' + log p, G ω' 0 u
  depth {ω Δ u} : W.char ω = p → Δ ≤ exp u / m → G ω 0 u ≤ G ω Δ u + e

theorem exists_periodic (L : Laws W κ) (v : AlgebraicPrime) (a : Avoids W K v.p M w) (hB : 1 ≤ B) (h : Capped K B C)
    (h' : Capped K B C') : ∃ G, Periodic W v.p (M ^ κ) ((2 * B) ^ 2 / M) G ∧ ∀ ω Δ u q e, W.char ω = v.p →
      (∀ σ : GalQ, W.pri ω = σ • v → |GaussianFoundations.Flag.pair ((W.red ω Δ).flag (horizontal W w C (exp u) σ))
        ((W.red ω Δ).flag (horizontal W w C' (exp u) σ)) - q| ≤ e) → |G ω Δ u - q| ≤ e := by
  have pos : 0 < B := by linarith
  obtain ⟨g, hg⟩ := v.exists_smul_base
  have m := marks_rescale a pos h g
  have m' := marks_rescale a pos h' g
  have := finiteIndex_of_isOpen K.H.isOpen
  set f := K.H.toSubgroup.index
  have hf : 0 < f := Nat.pos_of_ne_zero this.index_ne_zero
  have hF : (AlgebraicPrime.base v.p).frob ^ f ∈ K.H := K.H.toSubgroup.pow_index_mem _
  let P := orbitPair W (horizontal W (w.translate g⁻¹) (rescale B g C)) (horizontal W (w.translate g⁻¹) (rescale B g C')) f
  have hc (ω) : Continuous fun u => P ω 0 (exp (u + log (2 * B))) :=
    ((continuous_finsetSum _ fun j _ => continuous_pair_flag _ (continuous_horizontal m.sees _)
      (continuous_horizontal m'.sees _)).div_const _).comp (continuous_id.add continuous_const)
  set c := B * ((∫ v, GaussianFoundations.Flag.mean (C v) ∂w.law) + ∫ v, GaussianFoundations.Flag.mean (C' v) ∂w.law) - B ^ 2 with ec
  refine ⟨fun ω Δ u => (2 * B) ^ 2 * P ω Δ (exp (u + log (2 * B))) + c,
    ⟨fun ω => (continuous_const.mul (hc ω)).add continuous_const, fun {ω ω'} t t' o o' => ?_, fun {ω Δ u} o le => ?_⟩, ?_⟩
  · have key (ω t) : ∫ u in t..t + log v.p, ((2 * B) ^ 2 * P ω 0 (exp (u + log (2 * B))) + c) =
        (2 * B) ^ 2 * (∫ u in t + log (2 * B)..t + log (2 * B) + log v.p, P ω 0 (exp u)) + log v.p * c := by
      rw [intervalIntegral.integral_add (((hc ω).intervalIntegrable _ _).const_mul _) intervalIntegrable_const,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_add_right fun u => P ω 0 (exp u),
        add_right_comm t]
      simp
    rw [key, key, L.period _ (t' + log (2 * B)) m m' hf hF o o']
  · have M0 : 0 < M := by linarith [a.two]
    have : P ω 0 (exp (u + log (2 * B))) ≤ P ω Δ (exp (u + log (2 * B))) + M⁻¹ :=
      L.depth m m' hf hF o (exp_pos _) <| le.trans <| by gcongr; linarith [log_nonneg (x := 2 * B) (by linarith)]
    rw [div_eq_mul_inv]
    nlinarith [sq_nonneg (2 * B)]
  · intro ω Δ u q e o H
    have f0 : (0 : ℝ) < f := by exact_mod_cast hf
    have key (τ : GalQ) : GaussianFoundations.Flag.pair ((W.red ω Δ).flag (horizontal W (w.translate g⁻¹) (rescale B g C) (exp (u + log (2 * B))) τ))
        ((W.red ω Δ).flag (horizontal W (w.translate g⁻¹) (rescale B g C') (exp (u + log (2 * B))) τ)) =
        ((GaussianFoundations.Flag.pair ((W.red ω Δ).flag (horizontal W w C (exp u) (τ * g⁻¹)))
          ((W.red ω Δ).flag (horizontal W w C' (exp u) (τ * g⁻¹))) - q) + (q - c)) / (2 * B) ^ 2 := by
      rw [exp_add, exp_log (by positivity), horizontal_rescale pos (exp_pos u) h.sees,
        horizontal_rescale pos (exp_pos u) h'.sees]
      simp only [System.Hom.flag_dil, System.Hom.flag_shift]
      rw [pair_dil (by positivity), GaussianFoundations.Flag.pair_shift_left, GaussianFoundations.Flag.pair_shift_right, GaussianFoundations.Flag.mean_shift, System.rate_eq, System.Hom.len_flag,
        System.Hom.len_flag, len_horizontal (exp_pos u) h.sees, len_horizontal (exp_pos u) h'.sees, ec]
      field_simp
      ring
    have bound := (Finset.abs_sum_le_sum_abs _ (Finset.range f)).trans <| Finset.sum_le_sum fun j _ =>
      H (W.frob ω ^ j * W.anchor ω * g⁻¹) <| by
        have : (AlgebraicPrime.base v.p).frob ^ j • AlgebraicPrime.base v.p = AlgebraicPrime.base v.p :=
          (MulAction.stabilizer GalQ (AlgebraicPrime.base v.p)).pow_mem (AlgebraicPrime.isFrob_frob (by simpa using a.good.1)).smul_eq j
        rw [Preworld.frob, conj_pow, inv_mul_cancel_right, mul_smul, inv_smul_eq_iff.2 hg.symm, mul_smul, Preworld.pri, o, this]
    simp only [P, orbitPair, key]
    rw [← Finset.sum_div, Finset.sum_add_distrib]
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at bound ⊢
    generalize (∑ j ∈ Finset.range f, _ : ℝ) = x at bound ⊢
    rwa [show (2 * B) ^ 2 * ((x + f * (q - c)) / (2 * B) ^ 2 / f) + c - q = x / f by field_simp; ring, abs_div,
      abs_of_pos f0, div_le_iff₀' f0]

omit [HeightAverageLaws] in
theorem Periodic.le {m e a b c θ t k : ℝ} {G} (h : Periodic W p m e G) (hp : p.Prime) {ω ω' : W.Place} (o : W.char ω = p)
    (o' : W.char ω' = p) (θ0 : 0 ≤ θ) (θ1 : θ ≤ 1) (ha : ∀ u ∈ Set.Icc 0 (log p), k * G ω 0 u ≤ a) (hb : ∀ u, b ≤ k * G ω' 0 u)
    (hc : ∀ u ∈ Set.Icc t (t + θ * log p), c ≤ k * G ω' 0 u) : θ * c + (1 - θ) * b ≤ a := by
  have P : 0 < log p := log_pos (by exact_mod_cast hp.one_lt)
  have i (ω x y) : IntervalIntegrable (fun u => k * G ω 0 u) volume x y :=
    ((h.continuous ω).intervalIntegrable _ _).const_mul k
  have e := congrArg (k * ·) (h.period 0 t o o')
  simp only [← intervalIntegral.integral_const_mul] at e
  rw [zero_add, ← intervalIntegral.integral_add_adjacent_intervals (i ω' t (t + θ * log p)) (i _ _ _)] at e
  have h1 := intervalIntegral.integral_mono_on P.le (i _ _ _) intervalIntegrable_const ha
  have h2 := intervalIntegral.integral_mono_on (by nlinarith) intervalIntegrable_const (i _ _ _) hc
  have h3 := intervalIntegral.integral_mono_on (a := t + θ * log p) (b := t + log p) (by nlinarith)
    intervalIntegrable_const (i _ _ _) fun u _ => hb u
  simp only [intervalIntegral.integral_const, smul_eq_mul] at h1 h2 h3
  exact le_of_mul_le_mul_left (by linarith) P

end ShtukaTheory.Shtuka.EveryPrime₂
