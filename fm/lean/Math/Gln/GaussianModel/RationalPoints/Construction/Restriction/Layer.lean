import Gln.GaussianModel.RationalPoints.Construction.Restriction.LayerSums
import Gln.GaussianModel.RationalPoints.ProfileCalculus.ThinLayers
import Gln.GaussianModel.RationalPoints.ProfileCalculus.KernelSlopes
import Gln.GaussianModel.Foundations.Slopes.TensorSlopes02

noncomputable section
namespace GaussianFoundations.Points.Construction.Cut
open Filter Topology MeasureTheory Rules Lin.Sub Tests
open Finset (range)
variable {L : Lin} [World L] {ι : Type} [Finite ι] {X : L.Sub ι} {Q Q' : L.Sub Unit}

theorem convexOn_h0 {Y Y' : L.Sub ι} (h : Bdl Y) (l : Y ≤ Y') : ConvexOn ℝ .univ (h0 Y Y') :=
  ⟨convex_univ, fun u _ v _ a b p q e => h0_le' h l fun X x k k' => by
    simp only [smul_eq_mul]; grw [← le_h0' x k k' u, ← le_h0' x k k' v]; rw [eq_sub_of_add_eq e]; linarith⟩

theorem layer_le {S : Set Site} {A : ℕ → L.Sub ι} (q : IsSubbundlePair Q' Q) (o : On S Q) (o' : On S Q') (x : IsSubbundlePair (Q'.pow ι) X) (t : ℕ → ℝ) (v : ℝ) (m : ℕ)
    (a : ∀ j ≤ m, Bdl (A j) ∧ On Sᶜ (A j)) (mono : ∀ j < m, A j ≤ A (j + 1)) :
    let Y (j) := X ⊓ (Q'.pow ι ⊔ A j ⊓ Q.pow ι)
    ht (Q'.pow ι) - ht (Y m) + (v + t m) * (rk (Y m) - rk (Q'.pow ι)) + ∑ j ∈ range m, (t j - t (j + 1)) * (rk (Y j) - rk (Q'.pow ι)) ≤
      h0 Q' Q v * rk (A m) + (rk Q - rk Q') * (h0 ⊥ (A 0) (t 0) + ∑ j ∈ range m, h0 (A j) (A (j + 1)) (t (j + 1))) := by
  have key {B' B : L.Sub ι} (b : IsSubbundlePair B' B) (i' : On Sᶜ B') (i : On Sᶜ B) (u : ℝ) :=
    have p := (adds_layer b q (On.indep_compl (Class.prod _ o' o) (Class.prod _ i' i)).symm).symm
    have s : IsSubbundlePair (_ ⊓ X) (_ ⊓ X) := ⟨Bdl.inf p.isSubbundlePair_tensor.1 x.2, Bdl.inf p.isSubbundlePair_tensor.2 x.2, inf_le_inf_right _ p.isSubbundlePair_tensor.3⟩
    ((le_h0 s s.2 s.3 le_rfl (v + u)).trans (h0_inf_le p.isSubbundlePair_tensor x.2 _)).trans (p.h0_le_add (-v) _)
  simp only [neg_neg, neg_add_cancel_left, inf_comm _ X] at key
  induction m with
  | zero =>
    have := key (isSubbundlePair_bot (a 0 le_rfl).1) (Class.bot _) (a 0 le_rfl).2 (t 0)
    simp [inf_eq_right.2 x.3] at this ⊢; linarith
  | succ m ih =>
    have := key ⟨(a m m.le_succ).1, (a _ le_rfl).1, mono m m.lt_succ_self⟩ (a m m.le_succ).2 (a _ le_rfl).2 (t (m + 1))
    have ih := ih (fun j l => a j (by omega)) fun j l => mono j (by omega)
    simp only [Finset.sum_range_succ] at ih ⊢; linarith

theorem layer_outside {A : L.Sub ι} (a : Bdl A) {ε : ℝ} (p : 0 < ε) : ∃ P, ∀ {S Q Q' X}, IsSubbundlePair Q' Q → On S Q → On S Q' → On Sᶜ A → Bdl X → X ≤ Q.pow ι → ∀ v,
    let Y := X ⊓ (Q'.pow ι ⊔ A ⊓ Q.pow ι)
    ht Y - ht X + (v + P) * (rk X - rk Y) ≤ h0 Q' Q v * (Nat.card ι - rk A) + (rk Q - rk Q') * ε := by
  obtain ⟨P, l⟩ := ((tendsto_h0 (isSubbundlePair_top a)).eventually_le_const p).exists
  refine ⟨P, fun {S Q Q' X} q o o' i x k v => ?_⟩
  have p := (adds_layer (isSubbundlePair_top a) q (On.indep_compl (Class.prod _ o' o) (Class.prod _ i (Class.top _))).symm).symm
  have s : IsSubbundlePair (_ ⊓ X) (_ ⊓ X) := ⟨Bdl.inf p.isSubbundlePair_tensor.1 x, Bdl.inf p.isSubbundlePair_tensor.2 x, inf_le_inf_right _ p.isSubbundlePair_tensor.3⟩
  have := ((le_h0 s s.2 s.3 le_rfl (v + P)).trans (h0_inf_le p.isSubbundlePair_tensor x _)).trans (p.h0_le_add (-v) _)
  simp only [neg_neg, neg_add_cancel_left, inf_comm _ X, top_inf_eq, inf_eq_left.2 (le_sup_of_le_right k), rk_top] at this ⊢
  nlinarith [rk_mono q.3]

variable [Sheaves L] [Places L] {Z : Flow} {c : Curve L Z} [c.Spectral] (F : Axis c) {φ ψ : Z → ℝ} {w ε : ℝ}

variable (c) in
def slope (w : ℝ) (φ : Z → ℝ) (z : Z) : ℝ := (w - mass φ) * Z.exp z + 2 * c.spectrum.eval φ z - comass φ

variable [c.spectrum.Growth]

theorem slope_add_smul (f : Test φ) (g : Test ψ) (s : ℝ) (z) : slope c w (φ + s • ψ) z = (1 - s) * slope c w φ z + s * slope c w (φ + ψ) z := by
  simp only [slope, f.mass_add, f.comass_add, c.spectrum.eval_add f, g, g.smul s, mass_smul, comass_smul, c.spectrum.eval_smul]; ring

theorem integral_slope (f : Test φ) (g : Test ψ) (w) : (Integrable fun z => ψ z * slope c w φ z) ∧
    ∫ z, ψ z * slope c w φ z = (w - mass φ) * comass ψ + 2 * c.spectrum.pair φ ψ - comass φ * mass ψ := by
  have e (z) : ψ z * slope c w φ z = (w - mass φ) * (Z.exp z * ψ z) + 2 * (ψ z * c.spectrum.eval φ z) - comass φ * ψ z := by rw [slope]; ring
  have i := g.integrable_exp.const_mul (w - mass φ)
  have j := (c.spectrum.integrable_eval f g).const_mul 2
  have k := g.integrable.const_mul (comass φ)
  simp only [e, integral_sub (i.fun_add j) k, integral_add i j, integral_const_mul, c.spectrum.integral_eval f g]
  exact ⟨(i.add j).sub k, rfl⟩

theorem thin_layer (d : c.spectrum.Divisor φ) (room : mass φ < w) (le : w ≤ F.width) (z : Z) (p : 0 < ε) :
    ∃ U ∈ 𝓝 z, ∀ β ρ, Smooth β → HasCompactSupport β → tsupport β ⊆ U → Test ρ → ∀ᶠ t : ℝ in 𝓝[>] 0, Thin ε z (t • β) ∧
      (0 ≤ φ + t • ρ → F.width * h0 (F.K (φ + t • ρ + t • β) ⊓ F.T w) (F.K (φ + t • ρ) ⊓ F.T w) (-slope c w φ z) ≤ ε * mass (t • β)) := by
  obtain ⟨n, H⟩ : ∃ n : ℕ, ∀ χ β, Smooth χ → Below n (χ - φ) ((1 / (n + 1) : ℝ) • decay) → Smooth β → Thin (1 / (n + 1)) z β →
      c.spectrum.energy β ≤ 1 / (n + 1) * mass β → F.width * h0 (F.K (χ + β) ⊓ F.T w) (F.K χ ⊓ F.T w) (-slope c w φ z) ≤ ε * mass β := by
    by_contra! H
    choose χ β s b s' th en lt using H
    have T := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    have down {f u : Z → ℝ} {m n} (l : m ≤ n) (h : Below n f u) : Below m f u := by induction l; exact h; apply_assumption; exact h.pred
    have conv : Converges atTop (fun n => χ n - φ) 0 := ⟨fun n => (s n).test.sub d.test, .zero,
      fun m => ⟨1, (eventually_ge_atTop m).mono fun n l => (down l (b n)).mono fun x =>
        mul_le_mul_of_nonneg_right (div_le_one_of_le₀ (by simp) (by positivity)) (Real.exp_nonneg _)⟩,
      fun x => squeeze_zero_norm (fun n => (b n).le x) (by simpa using T.mul_const (decay x))⟩
    obtain ⟨n, l⟩ := (F.layer_slopes (φ := χ) (β := β) (z := z) d (by simpa using conv.add (.const d.test)) (fun n => (s n).nonneg) tendsto_const_nhds room (.of_forall fun _ => le)
      (fun δ q => (T.eventually_le_const q).mono fun n l => ⟨s' n, ⟨(th n).1, fun x => ((th n).2 x).trans l, fun x => ((th n).3 x).trans l⟩,
        (en n).trans (mul_le_mul_of_nonneg_right l (s' n).profile.mass_nonneg)⟩) p).exists
    refine (lt n).not_ge (le_trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (h1_nonneg ⟨F.bundle_kernel_inf_truncation ((s n).add (s' n)) w, F.bundle_kernel_inf_truncation (s n) w, ?_⟩ _)) F.width_pos.le) l)
    exact inf_le_inf_right _ (F.K_anti (s n).profile ((s n).add (s' n)).profile (le_add_of_nonneg_right (s' n).nonneg))
  have q : (0 : ℝ) < 1 / (n + 1) := by positivity
  generalize (1 / (n + 1) : ℝ) = δ at *
  refine ⟨_, inter_mem (Metric.closedBall_mem_nhds z p) (Metric.closedBall_mem_nhds z q), fun β ρ s k sub r => ?_⟩
  have tiny (x : ℝ) {ε} (p : 0 < ε) : ∀ᶠ t : ℝ in 𝓝[>] 0, t * x ≤ ε :=
    ((continuous_mul_const x).tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds |>.eventually_le_const p
  obtain ⟨C, -, b⟩ := r.exists_below n
  obtain ⟨M, top⟩ := s.continuous.bddAbove_range_of_hasCompactSupport k
  have thin {ε} (p : 0 < ε) (sub : tsupport β ⊆ Metric.closedBall z ε) : ∀ᶠ t : ℝ in 𝓝[>] 0, Thin ε z (t • β) := by
    filter_upwards [tiny M p, self_mem_nhdsWithin] with t l (o : 0 < t)
    exact ⟨(s.smul o.le).profile.isProfile k.mul_left, fun x => (mul_le_mul_of_nonneg_left (top ⟨x, rfl⟩) o.le).trans l,
      fun x => sub (subset_tsupport _ (right_ne_zero_of_mul x))⟩
  have en : ∀ᶠ t : ℝ in 𝓝[>] 0, t * c.spectrum.energy β ≤ δ * mass β := by
    obtain o | o := s.profile.mass_nonneg.eq_or_lt
    · have : c.spectrum.energy β = 0 := (c.spectrum.integral_eval s.test s.test).symm.trans
        (integral_eq_zero_of_ae (((integral_eq_zero_iff_of_nonneg s.nonneg s.test.integrable).1 o.symm).mono fun x e => by simp [e]))
      simp [this, ← o]
    · exact tiny _ (mul_pos q o)
  filter_upwards [thin p fun _ m => (sub m).1, thin q fun _ m => (sub m).2, en, tiny C q, self_mem_nhdsWithin] with t t₁ t₂ en l (o : 0 < t)
  refine ⟨t₁, fun pos => H _ _ ⟨d.test.add (r.smul t), pos⟩ ((b.smul t).congr (by simp) fun x => ?_) (s.smul o.le) t₂ ?_⟩
  · simpa [abs_of_pos o, mul_assoc, decay] using mul_le_mul_of_nonneg_right l (Real.exp_nonneg _ : 0 ≤ decay x)
  · rw [c.spectrum.energy_smul, mass_smul]; nlinarith

theorem tail_layer (f : Smooth φ) (g : Smooth ψ) (room : mass φ + mass ψ < w) (le : w ≤ F.width) : ∃ C, ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ β, Smooth β → s • ψ + β ≤ ψ →
    ∀ X : L.Sub ι, IsSubbundlePair ((F.K (φ + s • ψ + β) ⊓ F.T w).pow ι) X → X ≤ (F.K (φ + s • ψ) ⊓ F.T w).pow ι →
      F.width * (ht ((F.K (φ + s • ψ + β) ⊓ F.T w).pow ι) - ht X) ≤ C * (mass β + comass β + c.spectrum.energy β) := by
  have p := half_pos (sub_pos.2 room)
  obtain ⟨a, ma⟩ := c.spectrum.exists_margin f.test p
  obtain ⟨b, mb⟩ := c.spectrum.exists_margin g.test p
  have pair {f} (t : Test f) : ∃ C ≥ 0, ∀ β, Smooth β → c.spectrum.pair f β ≤ C * (mass β + comass β) := by
    obtain ⟨C, l⟩ := c.spectrum.exists_eval_le t
    refine ⟨|C|, abs_nonneg _, fun β s => ?_⟩
    rw [← c.spectrum.integral_eval t s.test, mass, comass, ← integral_add s.test.integrable s.test.integrable_exp, ← integral_const_mul]
    refine integral_mono (c.spectrum.integrable_eval t s.test) ((s.test.integrable.add s.test.integrable_exp).const_mul _) fun z => ?_
    have : √(Z.exp z) ≤ 1 + Z.exp z := by nlinarith [Real.sq_sqrt (Z.exp_pos z).le, sq_nonneg (√(Z.exp z) - 1)]
    have := mul_le_mul_of_nonneg_left ((le_abs_self _).trans ((l z).trans (mul_le_mul (le_abs_self C) this (by simp) (by simp)))) (s.nonneg z)
    dsimp; linarith
  obtain ⟨A, pA, hA⟩ := pair f.test
  obtain ⟨B, pB, hB⟩ := pair g.test
  refine ⟨Nat.card ι * (w + 2 * A + 2 * B + 1 + a + b), fun s ⟨s₀, s₁⟩ β k l X x sub => ?_⟩
  have h := f.add (g.smul s₀)
  have r : mass (φ + s • ψ + β) ≤ mass φ + mass ψ := f.test.mass_add g.test ▸ (h.add k).profile.mass_mono (f.add g).profile (by rw [add_assoc]; gcongr)
  have ⟨μ, ν, E⟩ := And.intro k.profile.mass_nonneg (And.intro k.profile.comass_nonneg (c.spectrum.energy_nonneg β))
  have m : c.spectrum.Margin (φ + s • ψ) (w - (mass φ + mass ψ)) (a + b) := (ma.add (mb.smul s₀)).mono (by nlinarith) (by nlinarith [mb.nonneg.2])
  have P : c.spectrum.pair (φ + s • ψ) β ≤ (A + B) * (mass β + comass β) := by
    grw [c.spectrum.pair_add_left f.test (g.test.smul s) k.test, c.spectrum.pair_smul_left, hA β k, hB β k, s₁]; linarith
  generalize φ + s • ψ = χ at *
  have e₁ := F.ht_K (h.add k) (r.trans_lt room) le
  have r₁ := F.rk_K_T (h.add k).profile le
  rw [h.test.mass_add k.test] at r e₁ r₁
  have e₀ := F.ht_K h (by linarith) le
  have r₀ := F.rk_K_T h.profile le
  rw [max_eq_left (by linarith)] at r₀ r₁
  have low := slopesGe_zero.1 ((alike_pow ι (isSubbundlePair_bot (F.bundle_kernel_inf_truncation h w))).ge (F.slopesGe_K h m (by linarith) le)) X x.2 (by simp) sub
  have ⟨a₀, b₀, μ', ν'⟩ := And.intro ma.nonneg.2 (And.intro mb.nonneg.2 (And.intro h.profile.mass_nonneg h.profile.comass_nonneg))
  have w₀ : 0 ≤ w := by linarith
  have := mul_le_mul_of_nonneg_left (rk_mono x.3) (by positivity : 0 ≤ comass χ + (a + b))
  have key : ht ((F.K χ ⊓ F.T w).pow ι) - (comass χ + (a + b)) * (rk ((F.K χ ⊓ F.T w).pow ι) - rk ((F.K (χ + β) ⊓ F.T w).pow ι)) ≤ ht X := by linarith
  have := F.width_pos
  grw [← key, ht_pow (F.bundle_kernel_inf_truncation h w), ht_pow (F.bundle_kernel_inf_truncation (h.add k) w), rk_pow, rk_pow]
  calc _ = Nat.card ι * (F.width * ht (F.K (χ + β) ⊓ F.T w) - F.width * ht (F.K χ ⊓ F.T w) +
        (comass χ + (a + b)) * (F.width * rk (F.K χ ⊓ F.T w) - F.width * rk (F.K (χ + β) ⊓ F.T w))) := by ring
    _ ≤ _ := by
      rw [e₀, e₁, r₀, r₁, h.test.comass_add k.test, c.spectrum.energy_add h.test k.test, mul_assoc]; gcongr _ * ?_
      have : 0 ≤ (mass χ + mass β + a + b) * comass β + w * mass β + (w + 2 * A + 2 * B + a + b) * c.spectrum.energy β := by positivity
      linarith

end GaussianFoundations.Points.Construction.Cut
