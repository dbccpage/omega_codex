import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.Defs
import Gln.GaussianModel.RationalPoints.Scalars.Maps
import Gln.GaussianModel.RationalPoints.Scalars.Basic
import Gln.GaussianModel.Foundations.CurveSquare.Smoothing.Basic

noncomputable section
namespace GaussianFoundations.Points.Construction.FlatSheaf
open Lin.Sub MeasureTheory Filter Topology
open Zeros (Spectrum)
variable {Z : Flow} {S : Spectrum Z} {k : Type} [Field k] {ι κ : Type} [Finite ι] [Finite κ] {U : Type} [AddCommGroup U] [Module ℝ U] [ShiftRightModule S U]
  {K : Lin} [Ranked K] [Module k K.M] [Linear k K] (W : FlatSheaf k U K) {x v : U} {X Y Y' Y'' : K.Sub ι} {E E' : K.Sub κ} {a b : ℝ}

instance : (W.ev x).KeepsScalars k := ⟨fun a => ⟨W.fin_scalar x a, (W.view x).ev_scalar a⟩⟩

theorem bundle_eval_of_fin (h : W.Fin x Y) : Bdl (W.ev x Y) := (W.view x).bdl h

theorem ht_nonneg (h : W.Fin x Y) : 0 ≤ W.ht x Y := GaussianFoundations.ht_nonneg (W.bundle_eval_of_fin h)
@[simp] theorem ht_top : W.ht x (⊤ : K.Sub ι) = 0 := by simp [FlatSheaf.ht, GaussianFoundations.ht_top]
@[simp] theorem ht_bot : W.ht x (⊥ : K.Sub ι) = 0 := by simp [FlatSheaf.ht]

theorem ht_fibre (f : Mat ι κ) (h : W.Fin x Y) (e : W.Fin x E) : W.ht x (Y ⊓ E.comap f) + W.ht x (Y.map f ⊔ E) ≤ W.ht x Y + W.ht x E := by
  simpa (disch := in_class) [FlatSheaf.ht] using GaussianFoundations.ht_fibre f (W.bundle_eval_of_fin h) (W.bundle_eval_of_fin e)

theorem ht_kfibre (f : Matrix κ ι k) (h : W.Fin x Y) (e : W.Fin x E) : W.ht x (Y ⊓ E.scalarComap f) + W.ht x (Y.scalarMap₂ f ⊔ E) ≤ W.ht x Y + W.ht x E := by
  simpa (disch := in_class) [FlatSheaf.ht] using GaussianFoundations.ht_kfibre f (W.bundle_eval_of_fin h) (W.bundle_eval_of_fin e)

theorem ht_kexact (f : Matrix κ ι k) (h : W.Fin x Y) : W.ht x (Y ⊓ scalarKer f) + W.ht x (Y.scalarMap₂ f) ≤ W.ht x Y := by
  simpa using W.ht_kfibre f h (Class.bot _)

theorem ht_sup_add_inf (h : W.Fin x X) (h' : W.Fin x Y) : W.ht x (X ⊔ Y) + W.ht x (X ⊓ Y) ≤ W.ht x X + W.ht x Y := by
  simpa [add_comm] using W.ht_fibre 1 h h'

theorem ht_sup_le (h : W.Fin x X) (h' : W.Fin x Y) : W.ht x (X ⊔ Y) ≤ W.ht x X + W.ht x Y := by
  linarith [W.ht_sup_add_inf h h', W.ht_nonneg (Class.inf _ h h')]

theorem ht_inf_le (h : W.Fin x X) (h' : W.Fin x Y) : W.ht x (X ⊓ Y) ≤ W.ht x X + W.ht x Y := by
  linarith [W.ht_sup_add_inf h h', W.ht_nonneg (Class.sup _ h h')]

theorem ht_map_le (f : Mat ι κ) (h : W.Fin x Y) : W.ht x (Y.map f) ≤ W.ht x Y := by simpa [FlatSheaf.ht, h] using GaussianFoundations.ht_map_le f (W.bundle_eval_of_fin h)
theorem ht_comap_le (f : Mat κ ι) (h : W.Fin x Y) : W.ht x (Y.comap f) ≤ W.ht x Y := by simpa [FlatSheaf.ht, h] using GaussianFoundations.ht_comap_le f (W.bundle_eval_of_fin h)

theorem flatHeight_scalarMap_le (f : Matrix κ ι k) (h : W.Fin x Y) : W.ht x (Y.scalarMap₂ f) ≤ W.ht x Y := by
  linarith [W.ht_kexact f h, W.ht_nonneg (show W.Fin x (Y ⊓ scalarKer f) by in_class)]

theorem ht_kcomap_le (f : Matrix ι κ k) (h : W.Fin x Y) : W.ht x (Y.scalarComap f) ≤ W.ht x Y := by
  have := W.ht_kfibre f (Class.top _) h
  rw [top_inf_eq, ht_top] at this
  linarith [W.ht_nonneg (show W.Fin x (scalarMap₂ f ⊤ ⊔ Y) by in_class)]

theorem ht_prod (h : W.Fin x Y) (e : W.Fin x E) : W.ht x (Y.prod E) = W.ht x Y + W.ht x E := by
  simpa [FlatSheaf.ht, h, e] using GaussianFoundations.ht_prod (W.bundle_eval_of_fin h) (W.bundle_eval_of_fin e)

theorem ht_reindex (e : ι ≃ κ) (h : W.Fin x Y) : W.ht x (Y.reindex e) = W.ht x Y := by simpa [FlatSheaf.ht, h] using GaussianFoundations.ht_reindex e (W.bundle_eval_of_fin h)

theorem ht_pi {κ : Type} [Fintype κ] {Y : κ → K.Sub ι} (h : ∀ j, W.Fin x (Y j)) : W.ht x (pi Y) = ∑ j, W.ht x (Y j) := by
  simpa [FlatSheaf.ht, h] using GaussianFoundations.ht_pi fun j => W.bundle_eval_of_fin (h j)

theorem ht_left (h : W.Fin x Y) : W.ht x (Y.left κ) = Nat.card κ * W.ht x Y := by simpa [FlatSheaf.ht, h] using GaussianFoundations.ht_left (κ := κ) (W.bundle_eval_of_fin h)
theorem ht_right (h : W.Fin x Y) : W.ht x (Y.right κ) = Nat.card κ * W.ht x Y := by simpa [FlatSheaf.ht, h] using GaussianFoundations.ht_right (κ := κ) (W.bundle_eval_of_fin h)
theorem ht_pow {Q : K.Sub Unit} (h : W.Fin x Q) : W.ht x (Q.pow κ) = Nat.card κ * W.ht x Q := by simpa [FlatSheaf.ht, h] using GaussianFoundations.ht_pow (ι := κ) (W.bundle_eval_of_fin h)

theorem fin_of_approx (h : ∀ ε > 0, ∃ X, W.Fin x X ∧ dist X Y ≤ ε ∧ W.ht x X ≤ a + ε) : W.Fin x Y ∧ W.ht x Y ≤ a := by
  have k (ε) (p : 0 < ε) : W.Fin x Y ∧ W.ht x Y ≤ a + ε := (W.closed x _).closure_subset <| Metric.mem_closure_iff.2 fun δ q => by
    obtain ⟨X, f, d, l⟩ := h _ (lt_min p (half_pos q))
    exact ⟨X, ⟨f, l.trans (by simp)⟩, dist_comm X Y ▸ (d.trans inf_le_right).trans_lt (half_lt_self q)⟩
  exact ⟨(k 1 one_pos).1, le_of_forall_pos_le_add fun ε p => (k ε p).2⟩

theorem fin_of_tendsto {β : Type*} {l : Filter β} {X : β → K.Sub ι} {c : β → ℝ} (t : Tendsto X l (𝓝 Y)) (s : Tendsto c l (𝓝 a))
    (h : ∃ᶠ n in l, W.Fin x (X n) ∧ W.ht x (X n) ≤ c n) : W.Fin x Y ∧ W.ht x Y ≤ a := W.fin_of_approx fun ε p =>
  let ⟨_, h, d, e⟩ := (h.and_eventually ((Metric.tendsto_nhds.1 t ε p).and (s.eventually_le_const (lt_add_of_pos_right a p)))).exists
  ⟨_, h.1, d.le, h.2.trans e⟩

theorem price_exists_height_le_add_mul_dist (h : W.Fin x Y) {ε : ℝ} (p : 0 < ε) : ∃ b ≥ 0, ∀ X, W.Fin x X → W.ht x Y ≤ W.ht x X + b * dist X Y + ε := by
  obtain ⟨δ, q, s⟩ := Metric.isOpen_iff.1 (W.closed (ι := ι) x (W.ht x Y - ε)).isOpen_compl Y fun m => (sub_lt_self _ p).not_ge m.2
  have n := W.ht_nonneg h
  refine ⟨W.ht x Y / δ, by positivity, fun X f => ?_⟩
  rcases lt_or_ge (dist X Y) δ with d | d
  · have : W.ht x Y - ε < W.ht x X := not_le.1 fun l => s d ⟨f, l⟩
    linarith [show 0 ≤ W.ht x Y / δ * dist X Y by positivity]
  · grw [← d, div_mul_cancel₀ _ q.ne']; linarith [W.ht_nonneg f]

variable (x Y) in
def inside : Super (K.Sub ι) where
  P X := W.Fin x X ∧ X ≤ Y
  d X := -W.ht x X
  nonempty := ⟨⊥, by simp⟩
  sup h k := ⟨Class.sup _ h.1 k.1, sup_le h.2 k.2⟩
  inf h k := ⟨Class.inf _ h.1 k.1, inf_le_of_left_le h.2⟩
  super h k := by linarith [W.ht_sup_add_inf h.1 k.1]
  bounded := ⟨0, fun _ h => neg_nonpos.2 (W.ht_nonneg h.1)⟩
  closed c := by
    convert (W.closed (ι := ι) x (-c)).inter (isClosed_Iic (a := Y)) using 1
    ext; simp [le_neg (a := c), and_right_comm, FlatSheaf.ht]

theorem neutral_iff : W.Neutral x Y ↔ W.Fin x Y ∧ W.ht x Y = 0 := and_congr_right fun h => and_iff_right (W.bundle_eval_of_fin h)
theorem neutral_iff_le : W.Neutral x Y ↔ W.Fin x Y ∧ W.ht x Y ≤ 0 := W.neutral_iff.trans (and_congr_right fun h => ((W.ht_nonneg h).ge_iff_eq').symm)
theorem fin_of_neutral (h : W.Neutral x Y) : W.Fin x Y := (W.neutral_iff.1 h).1
theorem ht_of_neutral (h : W.Neutral x Y) : W.ht x Y = 0 := (W.neutral_iff.1 h).2
theorem neutral_ev (h : W.Neutral x Y) : Neutral (W.ev x Y) := h.2

instance : (W.Neutral x).HasScalars k := ⟨fun a => ⟨W.fin_scalar x a, show Neutral _ from (W.view x).ev_scalar a ▸ Neutral.scalar a⟩⟩

theorem closed_neutral : (W.Neutral x).Closed := fun _ _ => by simp only [neutral_iff_le]; exact W.closed x 0

theorem ht_inf_neutral (h : W.Fin x X) (n : W.Neutral x Y) : W.ht x (X ⊓ Y) ≤ W.ht x X := by simpa [W.ht_of_neutral n] using W.ht_inf_le h n.1
theorem ht_sup_neutral (h : W.Fin x X) (n : W.Neutral x Y) : W.ht x (X ⊔ Y) ≤ W.ht x X := by simpa [W.ht_of_neutral n] using W.ht_sup_le h n.1

theorem form_nonneg (Y : K.Sub ι) (x) : 0 ≤ W.form Y x := (W.exists_form Y).choose_spec.1 x
theorem form_eq (h : W.Fin x Y) : W.form Y x = W.ht x Y := (W.exists_form Y).choose_spec.2 x h

theorem fin_neg (h : W.Fin x Y) : W.Fin (-x) Y := by simpa using W.fin_smul (-1) h
theorem fin_sub (h : W.Fin x Y) (h' : W.Fin v Y) : W.Fin (x - v) Y := sub_eq_add_neg x v ▸ W.fin_add h (W.fin_neg h')

@[simp] theorem ht_zero : W.ht 0 Y = 0 := by simp [← W.form_eq (W.fin_zero Y)]
theorem ht_smul (t : ℝ) (h : W.Fin x Y) : W.ht (t • x) Y = t ^ 2 * W.ht x Y := by simp [← W.form_eq h, ← W.form_eq (W.fin_smul t h)]
theorem ht_shift (z : Z) (h : W.Fin x Y) : W.ht (Probe.shift z x) Y = Z.exp z * W.ht x Y := by simp [← W.form_eq h, ← W.form_eq (W.fin_shift z h)]

theorem ht_add (h : W.Fin x Y) (h' : W.Fin v Y) : W.ht (x + v) Y = W.ht x Y + 2 * (W.form Y).bil x v + W.ht v Y := by
  rw [← W.form_eq h, ← W.form_eq h', ← W.form_eq (W.fin_add h h'), Form.apply_add]

theorem bil_of_neutral (x) (h : W.Neutral v Y) : (W.form Y).bil x v = 0 := by
  simpa [W.form_eq h.1, W.ht_of_neutral h] using (W.form Y).bil_sq_le x v (W.form_nonneg Y)

theorem ht_add_neutral (h : W.Fin x Y) (n : W.Neutral v Y) : W.ht (x + v) Y = W.ht x Y := by
  simp [W.ht_add h n.1, W.bil_of_neutral x n, W.ht_of_neutral n]

theorem neutral_zero (Y : K.Sub ι) : W.Neutral 0 Y := W.neutral_iff.2 ⟨W.fin_zero Y, W.ht_zero⟩

theorem neutral_add (h : W.Neutral x Y) (n : W.Neutral v Y) : W.Neutral (x + v) Y :=
  W.neutral_iff.2 ⟨W.fin_add h.1 n.1, (W.ht_add_neutral h.1 n).trans (W.ht_of_neutral h)⟩

theorem neutral_smul (t : ℝ) (h : W.Neutral x Y) : W.Neutral (t • x) Y :=
  W.neutral_iff.2 ⟨W.fin_smul t h.1, by rw [W.ht_smul t h.1, W.ht_of_neutral h, mul_zero]⟩

theorem neutral_shift (z : Z) (h : W.Neutral x Y) : W.Neutral (Probe.shift z x) Y :=
  W.neutral_iff.2 ⟨W.fin_shift z h.1, by rw [W.ht_shift z h.1, W.ht_of_neutral h, mul_zero]⟩

variable (Y) in
def domain : Submodule ℝ U := ⟨⟨⟨{x | W.Fin x Y}, W.fin_add⟩, W.fin_zero Y⟩, fun t _ => W.fin_smul t⟩

variable (Y) in
def kernel : Submodule ℝ U := ⟨⟨⟨{x | W.Neutral x Y}, W.neutral_add⟩, W.neutral_zero Y⟩, fun t _ => W.neutral_smul t⟩

@[simp] theorem mem_domain : x ∈ W.domain Y ↔ W.Fin x Y := .rfl
@[simp] theorem mem_kernel : x ∈ W.kernel Y ↔ W.Neutral x Y := .rfl

theorem fin_of_span {s : Set U} (h : ∀ v ∈ s, W.Fin v Y) (m : x ∈ Probe.span s) : W.Fin x Y := Probe.span_le (U := W.domain Y) h (fun z _ => W.fin_shift z) m

theorem neutral_of_span {s : Set U} (h : ∀ v ∈ s, W.Neutral v Y) (m : x ∈ Probe.span s) : W.Neutral x Y :=
  Probe.span_le (U := W.kernel Y) h (fun z _ => W.neutral_shift z) m

instance [FiniteDimensional ℝ U] : IsProbeSpace (W.domain Y) := ⟨inferInstance, fun z _ => W.fin_shift z⟩
instance [FiniteDimensional ℝ U] : IsProbeSpace (W.kernel Y) := ⟨inferInstance, fun z _ => W.neutral_shift z⟩

theorem fin_mul [FiniteDimensional ℝ U] (φ : S.N) (h : W.Fin x Y) : W.Fin (Probe.mul x φ) Y := IsProbeSpace.mul_mem (U := W.domain Y) h φ
theorem neutral_mul [FiniteDimensional ℝ U] (φ : S.N) (h : W.Neutral x Y) : W.Neutral (Probe.mul x φ) Y := IsProbeSpace.mul_mem (U := W.kernel Y) h φ

protected structure IsBundleQuotientAlong (x : U) (Y' Y : K.Sub ι) : Prop where
  left : W.Fin x Y'
  right : W.Fin x Y
  le : Y' ≤ Y

variable {W} in
theorem IsBundleQuotientAlong.ev (h : W.IsBundleQuotientAlong x Y' Y) : GaussianFoundations.IsSubbundlePair (W.ev x Y') (W.ev x Y) := ⟨W.bundle_eval_of_fin h.1, W.bundle_eval_of_fin h.2, (W.ev x).mono h.1 h.2 h.3⟩

variable {W} in
theorem IsBundleQuotientAlong.trans (h : W.IsBundleQuotientAlong x Y'' Y') (h' : W.IsBundleQuotientAlong x Y' Y) : W.IsBundleQuotientAlong x Y'' Y := ⟨h.1, h'.2, h.3.trans h'.3⟩

theorem isBundleQuotientAlong_bot (h : W.Fin x Y) : W.IsBundleQuotientAlong x ⊥ Y := ⟨Class.bot _, h, bot_le⟩
theorem isBundleQuotientAlong_top (h : W.Fin x Y) : W.IsBundleQuotientAlong x Y ⊤ := ⟨h, Class.top _, le_top⟩

theorem h0_sub_h1 (h : W.IsBundleQuotientAlong x Y' Y) (a : ℝ) : W.h0 x Y' Y a - W.h1 x Y' Y a = W.ht x Y' - W.ht x Y + a * (rk Y - rk Y') := by
  rw [← (W.ev x).rk_eq h.1, ← (W.ev x).rk_eq h.2]; exact GaussianFoundations.h0_sub_h1 ..

theorem h0_nonneg (h : W.IsBundleQuotientAlong x Y' Y) (a : ℝ) : 0 ≤ W.h0 x Y' Y a := GaussianFoundations.h0_nonneg h.ev a
theorem h1_nonneg (h : W.IsBundleQuotientAlong x Y' Y) (a : ℝ) : 0 ≤ W.h1 x Y' Y a := GaussianFoundations.h1_nonneg h.ev a
@[simp] theorem h0_self (h : W.Fin x Y) (a : ℝ) : W.h0 x Y Y a = 0 := GaussianFoundations.h0_self (W.bundle_eval_of_fin h) a
@[simp] theorem h1_self (h : W.Fin x Y) (a : ℝ) : W.h1 x Y Y a = 0 := GaussianFoundations.h1_self (W.bundle_eval_of_fin h) a
theorem h0_mono (h : W.IsBundleQuotientAlong x Y' Y) : Monotone (W.h0 x Y' Y) := GaussianFoundations.h0_mono h.ev
theorem h1_anti (h : W.IsBundleQuotientAlong x Y' Y) : Antitone (W.h1 x Y' Y) := GaussianFoundations.h1_anti h.ev
theorem continuous_h0 (h : W.IsBundleQuotientAlong x Y' Y) : Continuous (W.h0 x Y' Y) := GaussianFoundations.continuous_h0 h.ev
theorem continuous_h1 (h : W.IsBundleQuotientAlong x Y' Y) : Continuous (W.h1 x Y' Y) := GaussianFoundations.continuous_h1 h.ev
theorem tendsto_h0 (h : W.IsBundleQuotientAlong x Y' Y) : Tendsto (W.h0 x Y' Y) atBot (𝓝 0) := GaussianFoundations.tendsto_h0 h.ev
theorem tendsto_h1 (h : W.IsBundleQuotientAlong x Y' Y) : Tendsto (W.h1 x Y' Y) atTop (𝓝 0) := GaussianFoundations.tendsto_h1 h.ev
theorem h0_eq_zero (h : W.IsBundleQuotientAlong x Y' Y) (e : W.h0 x Y' Y b = 0) (l : a ≤ b) : W.h0 x Y' Y a = 0 := ((W.h0_mono h l).trans e.le).antisymm (W.h0_nonneg h a)
theorem h1_eq_zero (h : W.IsBundleQuotientAlong x Y' Y) (e : W.h1 x Y' Y a = 0) (l : a ≤ b) : W.h1 x Y' Y b = 0 := ((W.h1_anti h l).trans e.le).antisymm (W.h1_nonneg h b)

theorem h0_le_add (h : W.IsBundleQuotientAlong x Y' Y) (l : a ≤ b) : W.h0 x Y' Y b ≤ W.h0 x Y' Y a + (b - a) * (rk Y - rk Y') := by
  rw [← (W.ev x).rk_eq h.1, ← (W.ev x).rk_eq h.2]; exact GaussianFoundations.h0_le_add h.ev l

theorem h0_le_ht (h : W.IsBundleQuotientAlong x Y' Y) (a : ℝ) : W.h0 x Y' Y a ≤ W.ht x Y' + max a 0 * (rk Y - rk Y') := by
  rw [← (W.ev x).rk_eq h.1, ← (W.ev x).rk_eq h.2]; exact GaussianFoundations.h0_le_ht h.ev a

theorem h0_sub_le (h : W.IsBundleQuotientAlong x Y'' Y') (h' : W.IsBundleQuotientAlong x Y' Y) (a : ℝ) : W.h0 x Y'' Y' a ≤ W.h0 x Y'' Y a := GaussianFoundations.h0_sub_le h.ev h'.ev a
theorem h1_quot_le (h : W.IsBundleQuotientAlong x Y'' Y') (h' : W.IsBundleQuotientAlong x Y' Y) (a : ℝ) : W.h1 x Y' Y a ≤ W.h1 x Y'' Y a := GaussianFoundations.h1_quot_le h.ev h'.ev a
theorem h0_subadd (h : W.IsBundleQuotientAlong x Y'' Y') (h' : W.IsBundleQuotientAlong x Y' Y) (a : ℝ) : W.h0 x Y'' Y a ≤ W.h0 x Y'' Y' a + W.h0 x Y' Y a := GaussianFoundations.h0_subadd h.ev h'.ev a
theorem h1_subadd (h : W.IsBundleQuotientAlong x Y'' Y') (h' : W.IsBundleQuotientAlong x Y' Y) (a : ℝ) : W.h1 x Y'' Y a ≤ W.h1 x Y'' Y' a + W.h1 x Y' Y a := GaussianFoundations.h1_subadd h.ev h'.ev a

theorem le_h0 (h : W.IsBundleQuotientAlong x Y' Y) (f : W.Fin x X) (l : Y' ≤ X) (l' : X ≤ Y) (a : ℝ) : W.ht x Y' - W.ht x X + a * (rk X - rk Y') ≤ W.h0 x Y' Y a := by
  linarith [W.h0_sub_le ⟨h.1, f, l⟩ ⟨f, h.2, l'⟩ a, W.h0_sub_h1 ⟨h.1, f, l⟩ a, W.h1_nonneg ⟨h.1, f, l⟩ a]

theorem le_h1 (h : W.IsBundleQuotientAlong x Y' Y) (f : W.Fin x X) (l : Y' ≤ X) (l' : X ≤ Y) (a : ℝ) : W.ht x Y - W.ht x X - a * (rk Y - rk X) ≤ W.h1 x Y' Y a := by
  linarith [W.le_h0 h f l l' a, W.h0_sub_h1 h a]

theorem h0_inf_le (h : W.IsBundleQuotientAlong x Y' Y) (f : W.Fin x X) (a : ℝ) : W.h0 x (Y' ⊓ X) (Y ⊓ X) a ≤ W.h0 x Y' Y a := by
  simpa [FlatSheaf.h0, h.1, h.2, f] using GaussianFoundations.h0_inf_le h.ev (W.bundle_eval_of_fin f) a

theorem h1_sup_le (h : W.IsBundleQuotientAlong x Y' Y) (f : W.Fin x X) (a : ℝ) : W.h1 x (Y' ⊔ X) (Y ⊔ X) a ≤ W.h1 x Y' Y a := by
  simpa [FlatSheaf.h1, h.1, h.2, f] using GaussianFoundations.h1_sup_le h.ev (W.bundle_eval_of_fin f) a

theorem rk_kfibre (f : Matrix κ ι k) (X : K.Sub ι) (E : K.Sub κ) : rk (X ⊓ E.scalarComap f) + rk (X.scalarMap₂ f ⊔ E) = rk X + rk E := by
  have e := rk_kexact f (X ⊓ E.scalarComap f)
  rw [scalarMap_inf_scalarComap, inf_assoc, inf_eq_right.2 (scalarComap_mono f bot_le)] at e
  linarith [rk_sup_add_inf (X.scalarMap₂ f) E, rk_kexact f X]

theorem h0_le_of_injective {f : Matrix κ ι k} (h : W.IsBundleQuotientAlong x Y' Y) (h' : W.IsBundleQuotientAlong x E' E) (l : Y.scalarMap₂ f ≤ E) (e : Y ⊓ E'.scalarComap f = Y') (a : ℝ) :
    W.h0 x Y' Y a ≤ W.h0 x E' E a := GaussianFoundations.h0_le h.ev fun X b m n => by
  have := h.2; have := h'.1
  have l : (W.ev x Y).scalarMap₂ f ≤ W.ev x E := by simpa [h.2] using (W.ev x).mono (by in_class) h'.2 l
  have e : W.ev x Y ⊓ (W.ev x E').scalarComap f = W.ev x Y' := by simp (disch := in_class) [← e]
  have i : X ⊓ (W.ev x E').scalarComap f = W.ev x Y' := le_antisymm (e ▸ inf_le_inf_right _ n) (le_inf m (e ▸ inf_le_right))
  have r := rk_kfibre f X (W.ev x E'); have s := GaussianFoundations.ht_kfibre f b (W.bundle_eval_of_fin h'.1)
  rw [i] at r s
  refine le_trans ?_ (GaussianFoundations.le_h0 h'.ev (Bdl.sup (Bdl.kmap (f := f) b) (W.bundle_eval_of_fin h'.1)) le_sup_right (sup_le ((scalarMap₂_mono f n).trans l) h'.ev.3) a)
  linear_combination s - a * r

theorem h1_le_of_surjective {f : Matrix κ ι k} (h : W.IsBundleQuotientAlong x Y' Y) (h' : W.IsBundleQuotientAlong x E' E) (l : Y'.scalarMap₂ f ≤ E') (e : Y.scalarMap₂ f ⊔ E' = E) (a : ℝ) :
    W.h1 x E' E a ≤ W.h1 x Y' Y a := GaussianFoundations.h1_le h'.ev fun X b m n => by
  have := h.1; have := h.2; have := h'.1
  have l : (W.ev x Y').scalarMap₂ f ≤ W.ev x E' := by simpa [h.1] using (W.ev x).mono (by in_class) h'.1 l
  have e : (W.ev x Y).scalarMap₂ f ⊔ W.ev x E' = W.ev x E := by simp (disch := in_class) [← e]
  have i : (W.ev x Y).scalarMap₂ f ⊔ X = W.ev x E := le_antisymm (sup_le (e ▸ le_sup_left) n) (e ▸ sup_le_sup_left m _)
  have r := rk_kfibre f (W.ev x Y) X; have s := GaussianFoundations.ht_kfibre f (W.bundle_eval_of_fin h.2) b
  rw [i] at r s
  refine le_trans ?_ (GaussianFoundations.le_h1 h.ev (Bdl.inf (W.bundle_eval_of_fin h.2) (Bdl.kcomap (f := f) b)) (le_inf h.ev.3 (scalarMap_le_iff_le_scalarComap.1 (l.trans m))) inf_le_left a)
  linear_combination s - a * r

theorem h0_eq_of_bijective {f : Matrix κ ι k} (h : W.IsBundleQuotientAlong x Y' Y) (h' : W.IsBundleQuotientAlong x E' E) (s : Y.scalarMap₂ f ⊔ E' = E) (i : Y ⊓ E'.scalarComap f = Y')
    (d : W.ht x Y - W.ht x Y' ≤ W.ht x E - W.ht x E') (a : ℝ) : W.h0 x Y' Y a = W.h0 x E' E a ∧ W.h1 x Y' Y a = W.h1 x E' E a := by
  have p := W.h0_le_of_injective h h' (s ▸ le_sup_left) i a
  have q := W.h1_le_of_surjective h h' (scalarMap_le_iff_le_scalarComap.2 (i ▸ inf_le_right)) s a
  have r := congrArg (a * ·) (rk_kfibre f Y E')
  simp only [s, i] at r
  constructor <;> linarith [W.h0_sub_h1 h a, W.h0_sub_h1 h' a]

theorem h0_kcomap_le (f : Matrix ι κ k) (h : W.IsBundleQuotientAlong x Y' Y) (a : ℝ) : W.h0 x (Y'.scalarComap f) (Y.scalarComap f) a ≤ W.h0 x Y' Y a :=
  W.h0_le_of_injective ⟨Class.kcomap _ h.1, Class.kcomap _ h.2, scalarComap_mono f h.3⟩ h (scalarMap_le_iff_le_scalarComap.2 le_rfl) (inf_eq_right.2 (scalarComap_mono f h.3)) a

theorem h1_scalarMap_le (f : Matrix κ ι k) (h : W.IsBundleQuotientAlong x Y' Y) (a : ℝ) : W.h1 x (Y'.scalarMap₂ f) (Y.scalarMap₂ f) a ≤ W.h1 x Y' Y a :=
  W.h1_le_of_surjective h ⟨Class.kmap _ h.1, Class.kmap _ h.2, scalarMap₂_mono f h.3⟩ le_rfl (sup_eq_left.2 (scalarMap₂_mono f h.3)) a

theorem h0_prod (h : W.IsBundleQuotientAlong x Y' Y) (e : W.IsBundleQuotientAlong x E' E) (a : ℝ) : W.h0 x (Y'.prod E') (Y.prod E) a = W.h0 x Y' Y a + W.h0 x E' E a := by
  simpa [FlatSheaf.h0, h.1, h.2, e.1, e.2] using GaussianFoundations.h0_prod h.ev e.ev a

theorem h1_prod (h : W.IsBundleQuotientAlong x Y' Y) (e : W.IsBundleQuotientAlong x E' E) (a : ℝ) : W.h1 x (Y'.prod E') (Y.prod E) a = W.h1 x Y' Y a + W.h1 x E' E a := by
  simpa [FlatSheaf.h1, h.1, h.2, e.1, e.2] using GaussianFoundations.h1_prod h.ev e.ev a

theorem h0_pi {κ : Type} [Fintype κ] {Y' Y : κ → K.Sub ι} (h : ∀ j, W.IsBundleQuotientAlong x (Y' j) (Y j)) (a : ℝ) : W.h0 x (pi Y') (pi Y) a = ∑ j, W.h0 x (Y' j) (Y j) a := by
  simpa [FlatSheaf.h0, (h _).1, (h _).2] using GaussianFoundations.h0_pi (fun j => (h j).ev) a

theorem h1_pi {κ : Type} [Fintype κ] {Y' Y : κ → K.Sub ι} (h : ∀ j, W.IsBundleQuotientAlong x (Y' j) (Y j)) (a : ℝ) : W.h1 x (pi Y') (pi Y) a = ∑ j, W.h1 x (Y' j) (Y j) a := by
  have := W.h0_sub_h1 (Y' := pi Y') (Y := pi Y) ⟨Class.pi _ fun j => (h j).1, Class.pi _ fun j => (h j).2, fun _ m => mem_pi.2 fun j => (h j).3 (mem_pi.1 m j)⟩ a
  have s := Finset.sum_congr (s₁ := .univ) rfl fun j _ => W.h0_sub_h1 (h j) a
  simp only [W.h0_pi h, W.ht_pi fun j => (h j).1, W.ht_pi fun j => (h j).2, rk_pi, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at this s
  linarith

theorem h0_neutral (h' : W.Neutral x Y') (h : W.Neutral x Y) (l : Y' ≤ Y) (a : ℝ) : W.h0 x Y' Y a = max a 0 * (rk Y - rk Y') := by
  rw [← (W.ev x).rk_eq h.1, ← (W.ev x).rk_eq h'.1]; exact GaussianFoundations.h0_neutral h'.2 h.2 ((W.ev x).mono h'.1 h.1 l) a

theorem h0_of_nonpos (h : W.IsBundleQuotientAlong x Y' Y) (n : W.Neutral x Y') (l : a ≤ 0) : W.h0 x Y' Y a = 0 := (slopesLe_neutral n.2 _).h0_eq h.ev (by simpa)

theorem h1_of_nonneg (h : W.IsBundleQuotientAlong x Y' Y) (n : W.Neutral x Y) (l : 0 ≤ a) : W.h1 x Y' Y a = 0 := (slopesGe_neutral n.2 _).h1_eq h.ev (by simpa)

section
variable {U' : Type} [AddCommGroup U'] [Module ℝ U'] [ShiftRightModule S U'] {K' : Lin} [Ranked K'] [Module k K'.M] [Linear k K'] {W} {W' : FlatSheaf k U' K'}
  {x' : U'} {E' E : K'.Sub κ} {c c' : ℝ} (h : W.IsBundleQuotientAlong x Y' Y) (h' : W'.IsBundleQuotientAlong x' E' E) (e : ∀ t, c * W.h0 x Y' Y t = c' * W'.h0 x' E' E t)
  (r : c * (rk Y - rk Y') = c' * (rk E - rk E'))
include h h' e r

theorem IsBundleQuotientAlong.ht_eq_of_h0 : c * (W.ht x Y - W.ht x Y') = c' * (W'.ht x' E - W'.ht x' E') := by
  refine sub_eq_zero.1 (tendsto_nhds_unique (f := fun t => c * W.h1 x Y' Y t - c' * W'.h1 x' E' E t) (l := atTop) (tendsto_const_nhds.congr fun t => ?_) ?_)
  · linear_combination c * W.h0_sub_h1 h t - c' * W'.h0_sub_h1 h' t - e t + t * r
  · simpa using ((W.tendsto_h1 h).const_mul c).sub ((W'.tendsto_h1 h').const_mul c')

theorem IsBundleQuotientAlong.h1_eq_of_h0 (t : ℝ) : c * W.h1 x Y' Y t = c' * W'.h1 x' E' E t := by
  linear_combination h.ht_eq_of_h0 h' e r - (c * W.h0_sub_h1 h t - c' * W'.h0_sub_h1 h' t - e t + t * r)

end
end GaussianFoundations.Points.Construction.FlatSheaf
