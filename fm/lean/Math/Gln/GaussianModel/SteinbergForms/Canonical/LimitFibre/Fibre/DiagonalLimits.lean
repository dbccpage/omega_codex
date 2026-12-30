import Gln.GaussianModel.SteinbergForms.Canonical.LimitFibre.Fibre.Frames
import Gln.GaussianModel.SteinbergForms.FilledFibre.Forms.SpannedSections
import Gln.GaussianModel.SteinbergForms.FilledFibre.Ultralimit.Localisation

noncomputable section
namespace SteinbergForms.Canonical.Sequence
open GaussianFoundations Maass RankTwoForms ValuedField Filter Topology Filling Filling.Limit Canonical.Limit
open SteinbergRankThree (Bop)
open SteinbergRankThree.Bop (Deep)
open Divisor (deg volume)
open Maass.Reduction.ValuationRanks.Valuations (diag)
variable [SteinbergRankThree.Datum] {n : ℕ} {I : Type} {𝒰 : Ultrafilter I} {K : I → Lin} [∀ i, Tensor (K i)] [∀ i, ValuedField (K i)] {M : I → ℝ}
  {V : ValuedProd 𝒰 K M} (𝒴 : Sequence n V) {D E : Divisor n} {t : ℝ} {S : Set Site}
variable {𝒴} {f u : 𝒴.Pt → Bop V.K}

theorem units : (𝒴.source.list ()).Units := fun {p} h e => ⟨h.mem, by
  obtain ⟨-, t, a, r, k⟩ := h.mem
  filter_upwards [r.extreme k (-1) (by norm_num; tauto) e, h.le] with x e l
  exact lattice_eq_ball (by simpa using l) (by linarith [show -1 * (lenIn 0 1 (p x) - 1) = 0 from e])⟩

variable (𝒴) in
def Whole (D : Divisor n) (f : 𝒴.Pt → Bop V.K) : Prop := ∃ a, 𝒴.Regular D 0 a ∧ 𝒴.Conv a f

theorem Whole.mul : 𝒴.Whole D f → 𝒴.Whole 0 u → 𝒴.Whole D (f * u) | ⟨_, h, x⟩, ⟨_, k, y⟩ => ⟨_, by simpa using h.mul k, x.mul y⟩

theorem exists_trim (h : (𝒴.source.list ()).Integral D f) : ∃ u, 𝒴.forms.Unital u ∧ 𝒴.Whole 0 u ∧ 𝒴.Whole D (f * u) := by
  have := 𝒴.neZero; have := 𝒴.unbounded
  obtain ⟨-, t, a, r, k⟩ := h.mem
  obtain ⟨C, one, big⟩ := ((eventually_ge_atTop 1).and (eventually_ge_atTop (-t))).exists
  replace r := r.mono (neg_le.1 big)
  obtain ⟨G, g, d⟩ := r.poles
  have z := tendsto_length (ae_le k) (-C) 0
  rw [show 𝒴.mean _ = 0 from (𝒴.source.vertex ()).length_eq_zero (by simpa using h.vanishes.ae) _] at z
  let H := Divisor.std n 1
  let e (ε : ℝ) (i) := volume (G i + ε • H) / volume (ε • H) * ((𝒴.Y i).gauss.length (-C * M i) (0 * M i) (a i) / M i)
  obtain ⟨ε, p, tε, small⟩ := exists_slow_pos (l := (𝒰 : Filter I)) (p := fun ε i => e ε i ≤ ε) fun ε p =>
    (((tendsto_volume (G := (G · + ε • H)) (E := D + ε • H) (by simpa only [map_add] using d.add_const _)).div_const _).mul z).eventually_le_const (by simpa)
  have hH (i) : (𝒴.Y i).gauss.height H = 0 := by simp only [H, Divisor.std_apply, map_sum, Pi.one_apply, (𝒴.Y i).gauss_height, Finset.sum_const_zero]
  have B (i) : ∃ b, (𝒴.Y i).gauss.Integral (ε i • H) b ∧ (∀ᶠ y in (𝒴.Y i).gauss.mean.ae, Deep 0 (a i y * b y)) ∧
      1 - e (ε i) i ≤ (𝒴.Y i).gauss.length 0 (M i) b / M i := by
    have m := 𝒴.pos i
    have v : (𝒴.Y i).gauss.Vanishes (G i) (-C * M i + (𝒴.Y i).gauss.height (G i)) (a i) :=
      ((𝒴.Y i).gauss.vanishes_iff_ae (g i).2).2 (by simpa [Bop.deep_iff] using r.deep i)
    obtain ⟨b, int, -, w, l⟩ := (𝒴.Y i).gauss.exists_kernel_mod (S := ∅) (θ := C * M i) (by simp)
      ((v.vanishes_power_mul (C * M i - (𝒴.Y i).gauss.height (G i))).mono (by linarith)).integral (fun _ => (Bop.exists_on _).choose_spec.2.mono (by simp))
      (Divisor.ample_std.smul (p i)) (by positivity)
    refine ⟨b, int, w.ae.mono fun y l => Bop.deep_iff.2 ?_, ?_⟩
    · simpa [mul_assoc, twist_le_iff, hH, H] using l
    have := le_of_abs_le ((𝒴.Y i).gauss.abs_length_sub_le 0 (C * M i) 0 (M i) b)
    rw [abs_of_nonneg (by nlinarith)] at this
    simp only [Frames.List.depth, Frames.List.length_power_mul, sub_self, map_smul, hH, H, smul_zero, neg_zero, sub_zero,
      show ∀ x : ℝ, -x - (C * M i - x) = -C * M i by intro; ring] at l
    rw [le_div_iff₀ m, sub_mul, mul_assoc, div_mul_cancel₀ _ m.ne', zero_mul]; simp only [sub_self, abs_zero] at this; linarith
  choose b int deep long using B
  have rb : 𝒴.Regular 0 0 b := ⟨⟨_, fun i => ⟨smul_nonneg (p i).le (Divisor.std_nonneg zero_le_one), (int i).mem⟩, by
    simpa only [map_smul, zero_smul, map_zero] using tε.smul_const (deg H)⟩, fun i => by simpa [Bop.deep_iff, hH, -Bop.deep_zero_iff] using (int i).vanishes.ae⟩
  obtain ⟨u, m, -, c⟩ := rb.exists_form (S := ∅) fun _ _ => (Bop.exists_on _).choose_spec.2.mono (by simp)
  refine ⟨u, units (rb.integral c m) (le_antisymm (𝒴.mean.le_const fun _ => by simpa using (lenIn_mem 0 1 _).2) ?_), ⟨b, rb, c⟩, a * b,
    ⟨by simpa using (r.mul rb).1, by simpa only [zero_mul] using! deep⟩, k.mul c⟩
  exact le_of_tendsto_of_tendsto (by simpa using tε.const_sub 1) (tendsto_length (ae_le c) 0 1) (small.mono fun i l => by
    simp only [zero_mul, one_mul]; linarith [long i])

theorem exists_unit {J : Type} (s : Finset J) {D : J → Divisor n} {f : J → _} (c : S.Countable) (h : ∀ j, (𝒴.source.list ()).Integral (D j) (f j))
    (o : ∀ j, Off S (f j)) : ∃ u, 𝒴.forms.Unital u ∧ Off S u ∧ 𝒴.Whole 0 u ∧ ∀ j ∈ s, 𝒴.Whole (D j) (f j * u) := by
  obtain ⟨u, i, w, k⟩ : ∃ u, 𝒴.forms.Unital u ∧ 𝒴.Whole 0 u ∧ ∀ j ∈ s, 𝒴.Whole (D j) (f j * u) := by
    induction s using Finset.cons_induction with
    | empty => exact ⟨1, .one, ⟨1, .const (c := fun _ => 1) (by simp), .one⟩, by simp⟩
    | cons j s _ k =>
      obtain ⟨u, i, w, k⟩ := k
      obtain ⟨v, i', w', k'⟩ := exists_trim ((h j).mul (i.integral (Y := 𝒴.source.frames) _) (add_zero _))
      exact ⟨u * v, i.mul i', w.mul w', by simpa [← mul_assoc, k'] using fun j m => (k j m).mul w'⟩
  obtain ⟨g, e, p⟩ := 𝒴.forms.exists_perm_off (a := fun j : s => f j) (b := fun _ : Unit => u) c (fun j => ⟨_, (h j).mem⟩) (o ·) fun _ => ⟨_, i.mem⟩
  have W {D f} : 𝒴.Whole D f → 𝒴.Whole D (g • f) | ⟨_, h, k⟩ => ⟨_, h.perm g, k.perm g⟩
  exact ⟨_, i.perm g, p (), W w, fun j m => by simpa only [smul_mul', e ⟨j, m⟩] using W (k j m)⟩

theorem exists_conv_of_fraction (h : 𝒴.forms.IsFraction D f) : ∃ a, 𝒴.Conv a f := by
  obtain ⟨-, u, ⟨⟨-, -, p, -, x⟩, i⟩, g, ⟨-, -, q, -, y⟩, e⟩ := h
  choose b d pr _ _ near using fun i y => (p i y).exists_right_inverse (M i)
  obtain ⟨w, z, -⟩ := exists_conv (𝒴 := 𝒴) (a := b) (t := -1) (T := .univ) (by simp [d]) fun _ _ => (Bop.exists_on _).choose_spec.2.mono (by simp)
  refine ⟨q * b, ?_⟩
  filter_upwards [x, y, z, i, e] with t x y z i e
  obtain ⟨v, l, inv, -⟩ := Bop.exists_inverse_of_lattice i
  have A := ((x.mul z).mul (x.mul z)).unique (x.mul z) (.of_forall fun _ => (pr ..).idem)
  have B : Deep 1 (1 - u t * w t) := by
    simpa [sub_mul, mul_assoc, inv] using ((x.sub ((x.mul z).mul x)).deep 𝒴.scaled (t := 1) (by simp [near])).mul (Bop.deep_iff.2 l.le) (add_zero _).ge
  have C := norm_mul_le (1 - u t * w t) (1 - u t * w t)
  rw [(IsIdempotentElem.one_sub A).eq] at C
  have := B.trans_lt (Real.rpow_lt_one_of_one_lt_of_neg Bop.one_lt (by simp))
  have : 1 = u t * w t := sub_eq_zero.1 (norm_le_zero_iff.1 (by nlinarith))
  simpa [← e, mul_assoc, ← this] using y.mul z

theorem limits : (𝒴.source.list ()).Limits := by
  classical
  intro J A _ _ D E ε q u c s t L S cS tε int frac lim
  have := 𝒴.unbounded
  obtain ⟨T, cT, off, eq⟩ : ∃ T : Set Site, T.Countable ∧ (∀ k j, Off T (q k j)) ∧ ((∀ k j, Off S (q k j)) → T = S) := by
    by_cases h : ∀ k j, Off S (q k j)
    exacts [⟨S, cS, h, fun _ => rfl⟩, ⟨∅, by simp, fun _ _ _ => (Bop.exists_on _).choose_spec.2.mono (by simp), (h · |>.elim)⟩]
  obtain ⟨F, tF⟩ := exists_seq_tendsto (atTop : Filter (Finset J))
  choose w unit o _ W using fun k => exists_unit (F k) cT (int k) (off k)
  have H (k j) : ∃ a, 𝒴.Regular (D j + (ε k • E)⁺) 0 a ∧ (∀ i, Off T (a i)) ∧ (j ∈ F k → 𝒴.Conv a (q k j * w k)) := by
    by_cases m : j ∈ F k; swap; · exact ⟨0, .zero, fun _ => .zero, (m · |>.elim)⟩
    obtain ⟨a, r, c⟩ := W k j m
    obtain ⟨a, r, c, o⟩ := r.exists_off c cT (𝒴.forms.mul_mem (int k j).mem (unit k).mem) ((off k j).mul (o k))
    exact ⟨a, r.widen (by grw [← le_posPart]), o, fun _ => c⟩
  choose a reg oa conv using H
  choose G g tG using fun k j => (reg k j).poles
  choose γ hγ using fun α j => exists_conv_of_fraction (𝒴 := 𝒴) (frac α j).choose_spec
  have tE : Tendsto (fun k => deg (ε k • E)⁺) atTop (𝓝 0) := by
    have l (k) : (ε k • E)⁺ ≤ |ε k| • |E| := fun l => show max (ε k * E l) 0 ≤ |ε k| * |E l| by simp [← abs_mul, le_abs_self]
    exact tendsto_pi_nhds.2 fun x => squeeze_zero (fun _ => Divisor.deg_nonneg (posPart_nonneg _) x) (fun k => Divisor.deg_le (l k) x)
      (by simpa using tε.abs.mul_const (deg |E| x))
  obtain ⟨m, h⟩ := exists_diagonal (l := (𝒰 : Filter I)) (A := fun _ => ℕ) (C := (J ⊕ A) × ℕ) (p := fun x i k => x.1.elim (fun j => dist (deg (G k j i)) (deg (D j)))
      (fun α => dist ((𝒴.Y i).gauss.length (s α * M i) (t α * M i) ((∑ j ∈ u α, γ α j * a k j) i) / M i) (L α)) < 1 / (x.2 + 1)) fun z => by
    refine (z.eventually_all (l := (atTop : Filter ℕ)).2 ?_).exists.elim fun k h => (z.eventually_all.2 h).mono fun _ h => ⟨k, h⟩
    rintro ⟨j | α, r⟩ -
    · exact (Metric.tendsto_nhds.1 (tE.const_add (Divisor.deg (D j))) _ (Nat.one_div_pos_of_nat (n := r))).mono fun k h =>
        ((tG k j).dist (tendsto_const_nhds (x := Divisor.deg (D j)))).eventually_lt_const (by simpa using h)
    filter_upwards [Metric.tendsto_nhds.1 (lim α) _ (Nat.one_div_pos_of_nat (n := r)), tF.eventually_ge_atTop (u α)] with k h l
    have := Conv.sum (u α).attach fun j => (hγ α j).mul (conv k j (l j.2))
    rw [Finset.sum_attach _ fun j => γ α j * a k j, Finset.sum_attach _ fun j => c α j * (q k j * w k)] at this
    refine ((tendsto_length (ae_le this) _ _).dist tendsto_const_nhds).eventually_lt_const (lt_of_eq_of_lt (congrArg (dist · _) ?_) h)
    simp only [← mul_assoc, ← Finset.sum_mul]
    exact ((𝒴.source.list ()).length_eq_of_lattice ((unit k).lattice_eq .rfl) _ _).symm
  have near {X : Type} [PseudoMetricSpace X] {f : I → X} {x} (h : ∀ r : ℕ, ∀ᶠ i in 𝒰, dist (f i) x < 1 / (r + 1)) : Tendsto f 𝒰 (𝓝 x) :=
    Metric.nhds_basis_ball_inv_nat_succ.tendsto_right_iff.2 fun r _ => h r
  have R (j) : 𝒴.Regular (D j) 0 fun i => a (m i) j i :=
    ⟨⟨_, fun i => (g (m i) j i).imp_left (le_add_of_nonneg_right (posPart_nonneg _)).trans, near fun r => h (.inl j, r)⟩, fun i => (reg _ j).deep i⟩
  choose x mem ox cx using fun j => (R j).exists_form fun i => oa _ j i
  exact ⟨x, fun j => (R j).integral (cx j) (mem j), fun h => eq h ▸ ox, fun α => tendsto_nhds_unique
    (tendsto_length (ae_le (Conv.sum (u α) fun j => (hγ α j).mul (cx j))) _ _) (by simpa using near fun r => h (.inr α, r))⟩

end SteinbergForms.Canonical.Sequence
