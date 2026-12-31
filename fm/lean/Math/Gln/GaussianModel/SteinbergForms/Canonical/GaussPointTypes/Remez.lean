import Gln.GaussianModel.SteinbergForms.Canonical.GaussPointTypes.ExpressionTests
import Gln.GaussianModel.SteinbergForms.FilledFibre.Forms.Main
import Gln.GaussianModel.SteinbergForms.FilledFibre.FractionOperators.GeneralSections
import Gln.GaussianModel.SteinbergForms.HodgeMetric.Flags.RemezMeans

noncomputable section
namespace SteinbergForms.Canonical.Types
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Filter Topology SteinbergForms.Filling SteinbergForms.Filling.FilledFibreForms SteinbergForms.Cover.Flags
open SteinbergRankThree (Bop)
open SteinbergRankThree.Bop (Deep)
open SteinbergRankThree.Datum (ℓ)
open scoped MatrixGroups

variable {K : Lin} [Tensor K] [ValuedField K] {ι κ G : Type} [Finite ι] [Finite κ] [Group G] {t θ ε δ w u C : ℝ}

theorem len_layers (f : K.Map ι κ) {L : K.Mod ι} {Z} (b : L ≲ ball 0) (h : f.act L ≤ Z) (p : 0 ≤ t) :
    len (f.act L ⊓ twist t Z) (twist (t + 1) Z) + len (L ⊓ f.submodulePreimage (twist (t + 1) Z)) (twist 1 L) = rk (span L) := by
  have l : twist (t + 1) Z ≤ twist t Z := twist_le_twist (by simp) le_rfl
  have e : twist 1 (L ⊓ f.submodulePreimage (twist t Z)) = twist 1 L ⊓ f.submodulePreimage (twist (t + 1) Z) := by simp [twist_twist, add_comm]
  have k := len_eq_of_le_right (L ⊓ f.submodulePreimage (twist t Z)) (e.trans_le inf_le_right) ⟨1, le_rfl⟩
  have w : f.act (L ⊓ f.submodulePreimage (twist t Z)) ≲ twist (t + 1) Z := ⟨1, by rw [← act_twist, e, act_le_iff]; exact inf_le_right⟩
  have s : span L ≤ span (f.submodulePreimage (twist t Z)) := by simpa using span.mono (act_le_iff.1 h)
  rw [len_twist_self (L ⊓ f.submodulePreimage (twist t Z)) zero_le_one ((Within.of_le inf_le_left).trans b), ← len_act_eq _ _ _ w, act_inf_preact, inf_assoc,
    inf_of_le_right (preact_mono f l), e, len_inf_of_le (W := f.submodulePreimage _) inf_le_right, Hom.map_inf, inf_of_le_left s, one_mul] at k
  exact k.symm

def side (b : Bool) (θ : ℝ) (X : K.Sub ι) (N : K.Mod ι) : ℝ := if b then mark θ X N else rk X - mark θ X N

theorem side_mem (b) (X : K.Sub ι) (N) (p : 0 < θ) : side b θ X N ∈ Set.Icc (0 : ℝ) (Nat.card ι) := by
  unfold side; split <;> constructor <;> linarith [mark_nonneg X N p.le, mark_le_rk X N p, rk_le_card X]

theorem side_le (b) (X Y : K.Sub ι) (N) (p : 0 < θ) : side b θ X N ≤ side b θ Y N + 2 * distMod θ X Y := by
  unfold side; split <;> linarith [abs_le.1 (abs_mark_sub X Y N p), abs_le.1 (abs_rk_sub_le_distMod (θ := θ) X Y)]

variable [SteinbergRankThree.Datum] {n : ℕ} [n.AtLeastTwo] {Y : Fibre n K} {T : Y.Toric G} {a e : Y.Pt → Bop K} {φ : Y.Pt → ℝ}

variable (n) in
abbrev weight (w : ℝ) : Filling.Divisor n := .std n fun _ => w

theorem weight_add (w u) : weight n (w + u) = weight n w + weight n u := (Divisor.std n).map_add _ _

def Inner (v : Filter Y.Pt) : Prop := ∀ ⦃w a⦄, Y.gauss.Integral (weight n w) a → ∀ᶠ y in v, Deep 0 (a y)

theorem height_gauss (T : Y.Toric G) (w) : Y.gauss.height (weight n w) = 0 := T.vertex_zero ▸ height_std T (one_mem _) le_rfl (fun _ => rfl) _

theorem deep_iff {a : Bop K} : Deep t a ↔ a.lattice ≤ ball t := Bop.norm_le_iff

theorem inner_gauss (T : Y.Toric G) : Inner Y.gauss.mean.ae := fun _ _ h => by simpa [height_gauss T, deep_iff] using ((Y.gauss.integral_iff).1 h).ae

variable (n) in
def Wide (ε w u : ℝ) : Prop := 0 < u ∧ Divisor.volume (weight n w + weight n u) / Divisor.volume (weight n u) ≤ 1 + ε

variable (n) in
theorem exists_wide (w) (p : 0 < ε) : ∃ u, Wide n ε w u := by
  have e (u : ℝ) : weight n u = u • .std n 1 := by rw [← map_smul]; exact congrArg (Divisor.std n) (funext fun _ => (mul_one u).symm)
  simpa only [Wide, ← e] using ((eventually_gt_atTop 0).and ((Divisor.ample_std.tendsto_volume (weight n w)).eventually_le_const (lt_add_of_pos_right 1 p))).exists

theorem Wide.ample (h : Wide n ε w u) : (weight n u).Ample := fun _ => by simpa using h.1

theorem exists_layer (T : Y.Toric G) (wide : Wide n ε w u) (z : 0 ≤ ε) (h : Y.gauss.Integral (weight n w) a) (p : 0 ≤ t) :
    ∃ b, Y.gauss.Integral (weight n u) b ∧ Y.gauss.Integral (weight n (w + u)) (pw (-t) * a * b) ∧
      Y.gauss.length t (t + 1) a ≤ Y.gauss.length 0 1 (pw (-t) * a * b) + ε := by
  wlog o : Off Y.sites a generalizing a
  · obtain ⟨g, o⟩ := Y.exists_off Y.countable h.1
    obtain ⟨b, i, j, l⟩ := this (h.perm g) o
    have e : pw (-t) * a * g⁻¹ • b = g⁻¹ • (pw (-t) * g • a * b) := by ext1; simp [smul_mul', show g⁻¹ • (Bop.power K (-t)).1 = _ from (Bop.on_power ∅ _).fixed (by simp)]
    exact ⟨_, i.perm g⁻¹, e ▸ j.perm _, by rwa [e, Y.gauss.length_perm, ← Y.gauss.length_perm g]⟩
  have h' : Y.gauss.Integral (weight n (w + u) - weight n u) a := by simpa only [weight_add, add_sub_cancel_right]
  have k : Y.Acts (weight n u) (weight n (w + u)) a := ⟨h'.1, o⟩
  have c : Y.Acts (weight n (w + u)) (weight n (w + u)) (pw (-t)) := .const (Bop.on_power ..)
  have sum := len_layers _ (Y.gauss.bounded _) (Y.gauss.act_le_lattice h' o) p
  obtain ⟨s, is, -, -, ls, zs⟩ := Y.gauss.exists_form (inf_le_left (b := (Y.act (weight n u) (weight n (w + u)) a).submodulePreimage (twist (t + 1) (Y.gauss.lattice _))))
  obtain ⟨X, eX⟩ := exists_act_ball ((Within.of_le (inf_le_left (b := (Y.act (weight n u) (weight n (w + u)) a).submodulePreimage (twist t (Y.gauss.lattice _))))).trans
    (Y.gauss.bounded _))
  obtain ⟨b, ib, hb⟩ := Y.gauss.exists_forms (fun _ : Unit => X) (fun _ => eX.trans_le inf_le_left) fun (_ : Unit) _ => c.mul k
  specialize hb ()
  simp only [Fintype.sum_unique] at hb
  rw [k.act_power_mul, act_comp, act_comp, eX, act_scalarMap, act_inf_preact] at hb
  have le : twist (-t) ((Y.act (weight n u) (weight n (w + u)) a).act (Y.gauss.lattice _) ⊓ twist t (Y.gauss.lattice _)) ≤ Y.gauss.lattice _ :=
    le_twist_iff.1 inf_le_right
  refine ⟨_, (ib ()).1, Y.gauss.integral_iff.2 (hb.1 0 (by rwa [twist_zero])), ?_⟩
  replace hb := hb.2.2 1 le
  rw [len_twist_left _ _ _ ((Within.of_le inf_le_right).trans ⟨1 - t, by simp [twist_twist]⟩), neg_neg, twist_twist, Frames.rk_frame_eq wide.ample] at hb
  specialize ls 1
  rw [Y.gauss.span_lattice] at sum
  simp only [Frames.List.depth, height_gauss T, neg_zero, sub_zero] at hb ls
  have one : Y.gauss.length t (t + 1) a + Y.gauss.length 0 1 s ≤ 1 := by
    refine (Y.gauss.mean.map_add ..).ge.trans ((Y.gauss.mean.mono_ae (g := fun _ => 1) ?_).trans (by simp))
    filter_upwards [inner_gauss T h, inner_gauss T is, (zs k (act_le_iff.2 inf_le_right)).ae] with y da ds l
    have sum := len_layers (a y).val (L := ball 0) .rfl (deep_iff.1 da) p
    rw [height_gauss T, sub_zero, Pi.mul_apply, Bop.lattice, map_mul, act_mul, act_le_iff] at l
    simp only [twist_ball, add_zero] at sum
    grw [lenIn_eq (deep_iff.1 ds), len_mono_left (le_inf (deep_iff.1 ds) l) _]
    exact sum.trans_le (by simp)
  have top := (Y.gauss.length_le zero_le_one (pw (-t) * a * b ())).trans (by simpa using Y.gauss.rank_le_one _ : _ ≤ (1 : ℝ))
  have pos := Y.gauss.length_nonneg 0 1 (pw (-t) * a * b ())
  have r := Y.rk_frame_pos wide.ample
  nth_rw 1 [congrArg Divisor.volume (weight_add (n := n) w u)] at hb
  grw [wide.2] at hb
  have : 1 ≤ (1 + ε) * Y.gauss.length 0 1 (pw (-t) * a * b ()) + Y.gauss.length 0 1 s := le_of_mul_le_mul_left (by linarith) r
  nlinarith

variable (Y) in
def Draws (θ ε w : ℝ) (φ : Y.Pt → ℝ) : Prop := ∃ x, Y.gauss.Integral (weight n w) x ∧ θ * Y.gauss.mean φ ≤ Y.gauss.length 0 θ x + θ * ε ∧
  ∀ v, Inner (Y := Y) v → ∀ᶠ y in v, (x y).len θ ≤ θ * φ y

theorem exists_cut (N : K.Mod Unit) (p : 0 ≤ θ) : ∃ c : Bop K, ‖c‖ ≤ 1 ∧ ball 0 ⊓ c.val.submodulePreimage (ball θ) = ball 0 ⊓ (N ⊔ ball θ) := by
  obtain ⟨d, e⟩ : ∃ d : Bop K, d.lattice = ball 0 ⊓ (N ⊔ ball θ) :=
    let ⟨d, e⟩ := exists_act_ball (Within.of_le (inf_le_left (a := ball 0) (b := N ⊔ ball θ))); ⟨.mk d ⟨0, e.trans_le inf_le_left⟩, e⟩
  have one : 1 ≤ d.count θ := le_trans (by simp [lead]) (rk_mono (lead_mono le_rfl ((le_inf (ball_le_ball p) le_sup_right).trans e.ge)))
  obtain ⟨b, deep, proj, -, r, -⟩ := d.exists_right_inverse θ
  have ker {a : Bop K} (l : 1 ≤ a.rank) (M) : a.val.submodulePreimage (a.val.act M) = M := by
    have := a.val.rk_ker_add_range
    simp [preact_act, show a.val.ker = ⊥ from rk_eq_zero.1 (le_antisymm (by simp [Bop.rank] at this l; linarith) (rk_nonneg _))]
  have inv : d * b = 1 := Bop.ext <| Lin.Map.ext fun x => by
    obtain ⟨y, -, rfl⟩ := Lin.Map.mem_image.1 (show x ∈ (d * b).val.range from (eq_of_le_of_rk_le (le_top (a := (d * b).val.range)) (by simpa [Bop.rank] using one.trans r.ge)).ge trivial)
    exact congr(Bop.val $proj.idem y)
  have pre : b.val.submodulePreimage (ball 0) = d.lattice := by
    rw [← ker (one.trans (d.count_le_rank _)) (ball 0)]; ext x
    simp [mem_preact, Bop.lattice, show sub.onMap d.val (sub.onMap b.val x) = x by simpa using congr(sub.onMap (Bop.val $inv) x)]
  refine ⟨(Bop.power K θ).1 * b, by simpa [Deep] using show Deep 0 _ from Deep.mul ((deep_iff (t := θ) (a := (Bop.power K θ).1)).2 (by simp [Bop.lattice])) deep, ?_⟩
  rw [show ((Bop.power K θ).1 * b).val.submodulePreimage (ball θ) = b.val.submodulePreimage (ball 0) from eq_of_forall_le_iff fun M => by simp [← act_le_iff, twist_le_iff], pre, e, inf_left_idem]

theorem draws_side {u'} (T : Y.Toric G) (wide : Wide n ε w u) (wide' : Wide n ε (w + u) u') (z : 0 < ε) (h : a ∈ Y.forms (weight n w)) (big : 1 ≤ θ) (b N) :
    Draws Y θ (3 * ε) (w + u + u') fun y => side b θ (a y).val.range N := by
  have θ0 := one_pos.trans_le big
  obtain ⟨q, int, rank⟩ : ∃ q, Y.gauss.Integral (weight n (w + u)) (a * q) ∧ θ * (Y.gauss.rank a - 2 * ε) ≤ Y.gauss.length 0 θ (a * q) := by
    obtain ⟨s, i⟩ := (Y.gauss.eventually_integral h).exists
    obtain ⟨t, p, l⟩ : ∃ t ≥ 0, Y.gauss.rank (pw s * a) - ε ≤ Y.gauss.length t (t + 1) (pw s * a) := by
      generalize pw s * a = a at i
      obtain ⟨t, p, l⟩ := ((eventually_gt_atTop 0).and ((Y.gauss.tendsto_length i.1 0).eventually_const_le (sub_lt_self _ z))).exists
      exact ⟨t, p.le, l.trans ((div_le_iff₀' p).2 (by grw [length_le _ _ p.le, ← le_length _ _ (by simp)]; simp))⟩
    obtain ⟨b, -, int, k⟩ := exists_layer T wide z.le i p
    obtain ⟨q, e⟩ : ∃ q, pw (-t) * (pw s * a) * b = a * q := ⟨_, by rw [power_comm₂, power_comm₂ s, mul_assoc, mul_assoc]⟩
    rw [e] at int k
    rw [Y.gauss.rank_power_mul₂] at l
    refine ⟨q, int, le_trans (by rw [Weight.const_mul]; gcongr; change _ ≤ Y.gauss.length 0 1 (a * q); linarith)
      (Y.gauss.mean.mono (f := fun y => θ * lenIn 0 1 (a y * q y)) fun y => ?_)⟩
    simpa [rkMod, le_div_iff₀' θ0, lenIn] using rkMod_mono big (le_refl (a y * q y).lattice)
  obtain ⟨c, nc, ec⟩ := exists_cut N θ0.le
  have mem {y} (x : Bop K) (d : Deep 0 (a y * x)) : (a y * x).lattice ≤ lat (a y).val.range :=
    le_lat_iff.2 ⟨by simpa [Bop.lattice] using Lin.Map.image_mono _ le_top, deep_iff.1 d⟩
  have cut (X : K.Sub Unit) : θ * mark θ X N = len (lat X) (c.val.submodulePreimage (ball θ)) :=
    (mul_mark X N).trans (len_congr_right (by rw [lat, inf_assoc, inf_assoc, ec]))
  have ic : Y.gauss.Integral (weight n (w + u)) ((fun _ => c) * (a * q)) := (Frames.List.Integral.const nc).mul int
  have up {y} (d : Deep 0 (a y * q y)) : (c * (a y * q y)).len θ ≤ θ * mark θ (a y).val.range N := by
    rw [cut, ← Bop.len_preact]; exact len_mono_left (mem _ d) _ (Within.trans_le (by rw [ec]; within) (inf_le_right (a := ball 0)))
  have bdd : Bdd fun y => mark θ (a y).val.range N := .of_mem fun _ => side_mem true _ _ θ0
  have mean {w x} (i : Y.gauss.Integral (weight n w) x) : ∀ᶠ y in Y.gauss.mean.ae, Deep 0 (x y) ∧ lenIn 0 θ (x y) = (x y).len θ :=
    (inner_gauss T i).mono fun _ d => ⟨d, lenIn_eq (deep_iff.1 d) _⟩
  cases b <;> simp only [side, Bool.false_eq_true, ↓reduceIte]
  · obtain ⟨s, is, -, zero, l⟩ := Y.gauss.exists_kernel_mod Set.countable_empty ic (fun _ => by simp [Bop.On]) wide'.ample θ0.le
    have i : Y.gauss.Integral (weight n (w + u + u')) (a * q * s) := int.mul is (weight_add ..).symm
    refine ⟨_, i, ?_, fun v inner => ?_⟩
    · have k₁ := Y.gauss.mean.mono_ae (g := fun y => θ * mark θ (a y).val.range N) (((mean ic).and (mean int)).mono fun y h => h.1.2.trans_le (up h.2.1))
      have k₂ := Y.gauss.mean.mono_ae (f := fun y => lenIn 0 θ ((a * q) y) + lenIn 0 θ (s y)) (g := fun y => lenIn 0 θ ((a * q * s) y) + θ) <| by
        filter_upwards [mean int, mean is, mean i] with y a b c
        grw [a.2, b.2, c.2, a.1.len_le_mul θ (s y), b.1.colen θ0.le]; simp [add_assoc]
      have top := (Y.gauss.length_le θ0.le ((fun _ => c) * (a * q))).trans (mul_le_of_le_one_right (by linarith) (Y.gauss.rank_le_one _))
      have := Y.gauss.length_nonneg 0 θ ((fun _ => c) * (a * q))
      simp only [Frames.List.depth, height_gauss T, neg_zero, sub_zero] at l
      grw [wide'.2] at l
      simp only [Frames.List.length, Frames.List.rank, Bop.rank, Weight.map_add, Weight.map_sub, Weight.const_mul, Weight.const, Weight.IsMean.mass_eq] at *
      nlinarith
    rw [← weight_add] at zero
    filter_upwards [inner i, inner (Y.gauss.integral_iff.2 (neg_add_cancel θ ▸ zero.vanishes_power_mul (-θ)))] with y d z
    simp only [Pi.mul_apply, mul_assoc] at d z ⊢
    rw [deep_iff, lattice_power_mul, ← le_twist_iff, twist_ball, add_zero, Bop.lattice, map_mul, act_mul, act_le_iff] at z
    have k := len_eq_of_le_right (lat (a y).val.range) ((le_inf (ball_le_ball θ0.le) le_sup_right).trans (ec.ge.trans inf_le_right))
    rw [len_lat_ball _ θ0.le, ← cut] at k
    exact (len_mono_left (le_inf (mem _ d) z) _).trans (by linarith)
  refine ⟨_, ic.mul (Y.gauss.integral_iff.2 (height_gauss T u' ▸ Y.gauss.vanishes_one (Divisor.std_nonneg fun _ => wide'.1.le))) (weight_add ..).symm, ?_⟩
  rw [mul_one]
  refine ⟨?_, fun v inner => (inner int).mono fun _ => up⟩
  have k := Y.gauss.mean.mono_ae (f := fun y => θ * mark θ (a y).val.range N + lenIn 0 θ ((a * q) y))
      (g := fun y => lenIn 0 θ (((fun _ => c) * (a * q) : Y.Pt → _) y) + θ * (a y).rank) <| by
    filter_upwards [mean int, mean ic] with y d k
    have lo : ball θ ≤ c.val.submodulePreimage (ball θ) := (le_inf (ball_le_ball θ0.le) le_sup_right).trans (ec.ge.trans inf_le_right)
    have m := mem _ d.1
    have e := len_eq_of_le_left m (ball θ)
    rw [len_lat_ball _ θ0.le] at e
    rw [d.2, k.2, cut, len_eq_of_le_left m _, Bop.len_preact, Bop.rank, e]
    simp only [Bop.len, Pi.mul_apply]
    linarith [len_mono_right (lat (a y).val.range) (sup_le_sup_left lo (a y * q y).lattice)]
  simp only [Frames.List.length, Frames.List.rank, Weight.map_add, Weight.const_mul] at k rank ⊢
  nlinarith

theorem sum_count {a : Bop K} (d : Deep 0 a) (p : 0 ≤ t) (k : ℕ) : a.len (k * t) ≤ t * (∑ j : Fin k, a.count (j * t) + 1) ∧
    t * (∑ j : Fin k, a.count ((j + 1) * t) - 1) ≤ a.len (k * t) := by
  suffices a.len (k * t) ≤ t * (∑ j : Fin k, a.count (j * t) + a.count (k * t)) ∧ t * (∑ j : Fin k, a.count ((j + 1) * t) - a.count (k * t)) ≤ a.len (k * t) by
    constructor <;> nlinarith [(count_mem (k * t) a).2]
  induction k with
  | zero => simp [d.len, mul_nonneg p (a.count_nonneg _)]
  | succ k h =>
    have := a.len_sub_len_mem (show k * t ≤ (k + 1) * t by linarith)
    simp only [Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last, Nat.cast_succ]
    constructor <;> linarith [this.1, this.2]

theorem Draws.exists_flat {k : ℕ} (h : Draws Y θ δ w φ) (T : Y.Toric G) (wide : Wide n ε w u) (many : 1 ≤ k * ε) (c : 0 ≤ C) (big : k * (C + 1) ≤ θ) :
    ∃ x, Y.gauss.Integral (weight n (w + u)) x ∧ Y.gauss.mean φ ≤ share Y.gauss 1 x + (δ + 2 * ε) ∧
      ∀ v, Inner (Y := Y) v → ∀ᶠ y in v, (x y).count C ≤ φ y + ε := by
  obtain ⟨a, int, mean, le⟩ := h
  have z := pos_of_mul_pos_right (one_pos.trans_le many) k.cast_nonneg
  have k0 := pos_of_mul_pos_left (one_pos.trans_le many) z.le
  obtain ⟨t, rfl⟩ : ∃ t, θ = k * t := ⟨_, (mul_div_cancel₀ _ k0.ne').symm⟩
  rw [mul_le_mul_iff_right₀ k0] at big
  have t0 : 0 < t := by linarith
  choose b ib ix l using fun j : Fin k => exists_layer (t := j * t) T wide z.le int (by positivity)
  obtain ⟨x, ex⟩ : ∃ x : Fin k → Y.Pt → Bop K, ∀ j : Fin k, pw (-(j * t)) * a * b j = x j := ⟨_, fun _ => rfl⟩
  simp only [ex] at ix l
  obtain ⟨S, s, o⟩ := Y.exists_sites fun j => ⟨_, (ix j).1⟩
  obtain ⟨U, oU, pU, r⟩ := Bop.exists_proj_rank (K := K) (r := (k : ℝ)⁻¹) s (by positivity) (Nat.cast_inv_le_one k)
  obtain ⟨P, oP⟩ := Bop.Copies.exists_off (k := k) (e := 1) pU ⟨by simp [Deep], mul_one _⟩ (by simp [r, k0.ne']) s oU .one
  have rank (j) : (P.v j * P.w j).rank = U.rank := le_antisymm (by grw [← P.v_mul, Bop.rank_mul_le_left, Bop.rank_mul_le_right])
    (le_trans (by simp [← mul_assoc, P.w_mul_v, P.mul_w]) ((Bop.rank_mul_le_left (P.w j * (P.v j * P.w j)) (P.v j)).trans (Bop.rank_mul_le_right ..)))
  have mix (y θ) : k * ((∑ j, (fun _ => P.v j * P.w j) * x j : Y.Pt → Bop K) y).len θ = ∑ j, (x j y).len θ := by
    simp only [Finset.sum_apply, Pi.mul_apply]
    rw [P.orth.len_mix (fun j => (oP j).1.mul (oP j).2) (by simpa using (o · y))]; simp [rank, r, Finset.mul_sum, k0.ne']
  have iX : Y.gauss.Integral (weight n (w + u)) (∑ j, (fun _ => P.v j * P.w j) * x j) :=
    .sum fun j _ => (Frames.List.Integral.const (by simpa [Deep] using (P.orth.proj j).deep)).mul (ix j)
  generalize ∑ j, (fun _ => P.v j * P.w j) * x j = X at mix iX
  refine ⟨X, iX, ?_, fun v inner => ?_⟩
  · have k₁ := Y.gauss.mean.mono_ae (g := fun y => t * (∑ j : Fin k, (a y).count (j * t) + 1))
      ((inner_gauss T int).mono fun y d => (lenIn_eq (deep_iff.1 d) _).trans_le (sum_count d t0.le k).1)
    have k₂ := Y.gauss.mean.mono_ae (f := fun y => ∑ j, lenIn 0 1 (x j y)) (g := fun y => k * (X y).count 1) <| by
      filter_upwards [inner_gauss T iX, eventually_all.2 fun j => inner_gauss T (ix j)] with y d e
      simp only [lenIn_eq (deep_iff.1 (e _))]
      exact (mix y 1).ge.trans (by grw [d.len_le zero_le_one]; simp)
    have k₃ := Finset.sum_le_sum (s := .univ) fun (j : Fin k) _ => (le_length Y.gauss a (show j * t ≤ j * t + 1 by simp)).trans (l j)
    simp [share, Frames.List.length, Finset.sum_add_distrib] at k₁ k₂ k₃ mean ⊢
    exact le_of_mul_le_mul_left (by nlinarith) (mul_pos k0 t0)
  filter_upwards [le v inner, inner int, eventually_all.2 fun j => inner (ib j)] with y le d e
  have k₁ := Finset.sum_le_sum (s := .univ) (g := fun j : Fin k => (a y).count ((j + 1) * t)) fun j _ =>
    ((x j y).len_sub_len_mem (show C ≤ C + 1 by simp)).2.trans <| by
      rw [add_sub_cancel_left, one_mul, ← ex]
      exact ((e j).count_mul_right (t := C + 1) _).trans (Deep.count_mul_left (s := -(j * t)) (b := (Bop.power K (-(j * t))).1) (deep_iff.2 (by simp [Bop.lattice])) _)
  rw [Finset.sum_sub_distrib, ← mix, ← mix, ← mul_sub] at k₁
  grw [← ((X y).len_sub_len_mem (show C ≤ C + 1 by simp)).1] at k₁
  exact le_of_mul_le_mul_left (by nlinarith [(sum_count d t0.le k).2]) (mul_pos k0 t0)

theorem exists_power (h : Y.gauss.Integral (weight n w) a) (i : Y.gauss.Integral (weight n u) e) (m : ℕ) : ∃ x, Y.gauss.Integral (weight n (m * w + u)) x ∧
    (∀ y, (a y).count 1 ^ m * (e y).count 1 ≤ (x y).count (m + 1)) ∧
      ∀ C ≥ 0, ∀ v, Inner (Y := Y) v → ∀ᶠ y in v, (x y).count C ≤ (a y).count (C + 1) ^ m * (e y).count C := by
  induction m with
  | zero => exact ⟨e, by simpa, by simp⟩
  | succ m k =>
    obtain ⟨x, i, lo, hi⟩ := k
    obtain ⟨S, s, o⟩ := Y.exists_sites fun _ : Unit => ⟨_, i.1⟩
    obtain ⟨g, off⟩ := Y.exists_off s h.1
    refine ⟨g • a * x, (h.perm g).mul i (by rw [← weight_add]; congr 1; push_cast; ring), fun y => ?_, fun C p v inner => ?_⟩
    · have := (a y).count_nonneg 1
      grw [pow_succ', mul_assoc, lo, Nat.cast_succ, add_comm (m + 1 : ℝ), Pi.mul_apply, ← le_count_mul (off y) (o () y)]; simp
    filter_upwards [hi C p v inner, inner i, inner (h.perm g)] with y hi d d'
    have := (a y).count_nonneg (C + 1)
    grw [Pi.mul_apply, count_mul_le s (off y) (o () y) d' (C + 1), Pi.smul_apply, Bop.count_perm, hi, (d.small le_rfl).count_le (t := C - (C + 1))]
    simp [pow_succ', mul_assoc]

def Toward (r : Fin 2 → Fin n → ℝ) : Prop := 0 ≤ r ∧ ∀ k, r k 0 = 0

theorem inner_vertex (T : Y.Toric G) {b r} (m : b ∈ near n 1) (h : Toward r) : Inner (T.vertex b r).mean.ae := fun w _ i => by
  by_cases p : 0 ≤ Divisor.deg (weight n w)
  · simpa [height_std T m h.1 h.2, deep_iff] using ((T.vertex b r).integral_iff.1 ((gauss_le T m h.1).integral p (by rwa [T.vertex_zero]))).ae
  · exact Eventually.mono ((T.vertex b r).ae_le (Y.gauss.eq_zero_of_deg i.1 p)) fun _ e => by simp [e, deep_iff]

variable (T) in
def translate (g : G) (b : SL(n, ℚ_[ℓ])) (r : Fin 2 → Fin n → ℝ) : Weight Y.Pt := (T.vertex 1 r).mean.map (T.move (g, b⁻¹))

instance (g b r) : (translate T g b r).IsMean := ⟨Weight.IsMean.mass_eq (w := (T.vertex 1 r).mean)⟩

theorem length_translate {D} (m : a ∈ Y.forms D) (g b r s t) : translate T g b r (lenIn s t <| a ·) = (T.vertex b r).length s t a := by
  rw [← T.length_move (g, b⁻¹) b r s t m, inv_mul_cancel]; rfl

theorem inner_translate (T : Y.Toric G) (g) {b r} (m : b ∈ near n 1) (h : Toward r) : Inner (translate T g b r).ae := fun w a i => by
  have k := ((T.vertex 1 r).vanishes_iff_length (t := (T.vertex 1 r).height ((weight n w).mapDomain (b⁻¹ • ·))) (T.move_mem (g, b⁻¹) i.1)).2 fun s =>
    (length_translate i.1 ..).trans ((T.vertex b r).length_eq_zero (by simpa [deep_iff] using inner_vertex T m h i) s)
  simpa [translate, deep_iff] using k.ae

theorem remez_val {D b₀} {N : K.Mod (Fin (Y.dim D))} {φ} (V : IsVal T N φ) (i : b₀ ∈ near n 1) (L m : ℕ) :
    ∃ b ∈ near n L, φ (b₀ * b) (level 0 fun k => (L + m) * T.size k) ≤ φ 1 0 + (L + 2 * (n - 1)) * ∑ k, Divisor.deg D k * T.size k := by
  have z (k) (j : ℕ) : 0 ≤ j * T.size k := mul_nonneg j.cast_nonneg (T.size_pos k).le
  have p (k) (j : ℕ) : (0 : Fin 2 → ℝ) ≤ Pi.single k (j * T.size k) := Pi.single_nonneg.2 (z k j)
  have l₁ := V.lipschitz b₀ _ (z 0 L) (level_add 0 0 0 _)
  have l₂ := V.lipschitz b₀ _ (z 1 L) (level_add 0 (Pi.single 0 (L * T.size 0)) 1 _)
  obtain ⟨b, h, l₃⟩ := V.side (k := 0) (L := L) 0 m b₀ (fun _ _ _ l => near_anti l (shear_mem _ _ _)) (add_nonneg (p 0 L) (p 1 L)) (by simp) (by simp [level, z])
  obtain ⟨g, h', l₄⟩ := V.side (k := 1) (L := L) 0 m (b₀ * b) (fun _ _ _ l => near_anti l (shear_mem _ _ _)) (add_nonneg (add_nonneg (p 0 L) (p 1 L)) (p 0 m)) (by simp)
    (by simp [level, z])
  refine ⟨_, mul_mem h h', (le_of_eq_of_le (by rw [mul_assoc]; congr 2; ext k; fin_cases k <;> simp [add_mul]) l₄).trans ?_⟩
  simp only [zero_add, level_zero, Fin.sum_univ_two] at l₁ l₃ ⊢
  linarith [V.mono (le_of_entries T (b' := 1) (r := 0) (r' := 0) b₀ (one_mul _) fun k u v _ => ⟨0, by simpa using norm_entry i k v u, by simp⟩)]

theorem remez_at {κ Θ b₀} {L : ℕ} (R : Rate ε κ) (E : T.Ergodic) (m : Y.gauss.Integral (weight n w) a) (w0 : 0 < w) (θ0 : 0 < θ) (L0 : 1 ≤ L) (i : b₀ ∈ near n 1)
    (l : 4 * θ + 2 * (L + 2 * (n - 1)) * (w * (T.size 0 + T.size 1)) ≤ κ * Θ) :
    ∃ b ∈ near n L, ∀ r, 0 ≤ r → (∀ k, r k 0 = 0) → share Y.gauss θ a ≤ share (T.vertex (b₀ * b) r) Θ a + ε := by
  refine (Set.exists_mem_image (f := (b₀ * ·)) (s := near n L) (p := fun b => ∀ r, 0 ≤ r → (∀ k, r k 0 = 0) → _ ≤ share (T.vertex b r) Θ a + ε)).1 ?_
  have one : b₀ ∈ (b₀ * ·) '' near n L := ⟨1, one_mem _, mul_one _⟩
  have sub : (b₀ * ·) '' near n L ⊆ near n 1 := Set.image_subset_iff.2 fun _ m => mul_mem i (near_anti L0 m)
  by_contra! h
  choose! r p z bad using h
  have C0 : 0 ≤ (L + 2 * (n - 1)) * (w * (T.size 0 + T.size 1)) := by
    have := T.size_pos 0; have := T.size_pos 1; have : (0 : ℝ) ≤ n - 1 := by simp [NeZero.one_le]
    positivity
  obtain ⟨S, s, cover⟩ := exists_finset T ((isCompact_near L).image (continuous_const_mul b₀)) r
  obtain ⟨k, k0, h⟩ := R.exists_power E S
  have ample : (Divisor.std n fun _ => w).Ample := fun _ => by simpa
  replace h := h (r := r) (Θ := fun _ => Θ) ample m (T.vertex_zero ▸ height_std T (one_mem _) le_rfl (fun _ => rfl) _) θ0
    (by linarith [bad b₀ one, (share_mem (T.vertex b₀ (r b₀)) Θ a).1]) fun b x => have x := s b x
      ⟨gauss_le T (sub x) (p b x), height_std T (sub x) (p b x) (z b x) _, pos_of_mul_pos_right (by linarith) R.rate_pos.le, (bad b x).le⟩
  rw [gens_of_le] at h
  · have := Y.rk_frame_pos ample; have := R.pos
    exact h.not_gt (by positivity)
  by_contra x
  obtain ⟨φ, V⟩ := exists_isVal T (fun e => x (e.trans_le bot_le)) (LE.le.within inf_le_left)
  obtain ⟨j, deep⟩ := (S.eventually_all.2 fun b _ => eventually_all.2 fun k => eventually_all.2 fun i =>
    ((tendsto_atTop_add_const_left _ (L : ℝ) tendsto_natCast_atTop_atTop).atTop_mul_const (T.size_pos k)).eventually_ge_atTop (r b k i)).exists
  obtain ⟨b', near, l₁⟩ := remez_val V i L j
  obtain ⟨b, mb, l₂⟩ := cover _ ⟨b', near, rfl⟩
  have l₃ := (V b (r b) (k * κ * Θ)).1 (inf_le_right.trans (Finset.inf_le mb))
  have l₄ := V.mono (le_of_le T (b₀ * b') (r := r b) (r' := level 0 fun k => (L + j) * T.size k) fun k i => by
    by_cases e : i = 0 <;> simp [level, e, z b (s b mb), deep b mb])
  refine x (T.vertex_zero ▸ (V 1 0 _).2 ?_)
  simp only [map_nsmul, Divisor.deg_std, Pi.smul_apply, Fin.sum_univ_two] at l₁
  simp only [nsmul_eq_mul, Nat.cast_succ] at l₁
  linarith [V.mono l₂, mul_le_mul_of_nonneg_left l k.cast_nonneg, mul_le_mul_of_nonneg_left (Nat.one_le_cast.2 k0) C0]

variable (n) in
theorem exists_remez (ε0 : 0 < ε) (δ0 : 0 < δ) : ∃ η > 0, ∀ w > 0, ∀ L ≥ 1, ∀ S, ∃ C, ∀ {K : Lin} [Tensor K] [ValuedField K] {Y : Fibre n K} {G : Type} [Group G]
    {T : Y.Toric G} {a e b₀}, T.Ergodic → T.size 0 + T.size 1 ≤ S → a ∈ Y.forms (weight n w) → Y.gauss.Integral (weight n w) e → b₀ ∈ near n 1 → ∀ θ ≥ C, ∀ s ≥ 0, ∀ p N,
      (∀ b ∈ near n L, ∃ g r, Toward r ∧ (translate T g (b₀ * b) r).prob {y | ¬Deep C (e y) ∧ s < side p θ (a y).val.range N} ≤ η) →
        Y.gauss.mean.prob {y | (e y).lattice = ball 0 ∧ s + 3 * ε < side p θ (a y).val.range N} ≤ 4 * δ := by
  obtain ⟨m, small⟩ := exists_pow_lt_of_lt_one δ0 (show (1 + ε) / (1 + 2 * ε) < 1 by rw [div_lt_one] <;> linarith)
  have η0 : 0 < δ * (2 * ε) ^ m := by positivity
  refine ⟨_, η0, fun w w0 L L0 S => ?_⟩
  obtain ⟨ρ, ρ0, ρε⟩ := exists_between (lt_min ε0 (show 0 < ε * δ / 6 by positivity))
  rw [lt_min_iff] at ρε
  obtain ⟨u₁, h₁⟩ := exists_wide n w ρ0
  obtain ⟨u₂, h₂⟩ := exists_wide n (w + u₁) ρ0
  obtain ⟨u₃, h₃⟩ := exists_wide n (w + u₁ + u₂) ρ0
  obtain ⟨k, many⟩ := ((tendsto_natCast_atTop_atTop.atTop_mul_const ρ0).eventually_ge_atTop 1).exists
  obtain ⟨κ, R⟩ := exists_rate η0
  have W : 0 < m * (w + u₁ + u₂ + u₃) + w := by have := h₁.1; have := h₂.1; have := h₃.1; positivity
  obtain ⟨Θ, Θ0, rate⟩ := ((eventually_ge_atTop 0).and ((tendsto_id.const_mul_atTop R.rate_pos).eventually_ge_atTop
    (4 * (m + 1) + 2 * (L + 2 * (n - 1)) * ((m * (w + u₁ + u₂ + u₃) + w) * S)))).exists
  obtain ⟨C, c₁, c₂⟩ := ((eventually_gt_atTop (Θ + 1)).and (eventually_ge_atTop (k * (Θ + 1 + 1 + 1)))).exists
  refine ⟨C, fun {K _ _ Y G _ T a e b₀} E size ma ie mb θ big s s0 p N deep => ?_⟩
  obtain ⟨x, ix, mean, le⟩ := (draws_side T h₁ h₂ ρ0 ma (θ := θ) (by linarith) p N).exists_flat T h₃ many (by linarith) (c₂.trans big)
  obtain ⟨φ, eφ⟩ : ∃ φ : Y.Pt → ℝ, ∀ y, side p θ (a y).val.range N = φ y := ⟨_, fun _ => rfl⟩
  have mem (y) : φ y ∈ Set.Icc 0 1 := by simpa [eφ] using side_mem (θ := θ) p (a y).val.range N (by linarith)
  have := Bdd.of_mem mem
  simp only [eφ] at deep mean le ⊢
  obtain s1 | s1 := le_total 1 s
  · exact (Y.gauss.mean.prob_mono (t := ∅) fun y h => by linarith [h.2, (mem y).2]).trans (by simp [δ0.le])
  obtain ⟨X, iX, lo, hi⟩ := exists_power ix ie m
  have n1 : (0 : ℝ) ≤ n - 1 := sub_nonneg.2 (mod_cast NeZero.one_le)
  obtain ⟨b, nb, remez⟩ := remez_at (θ := m + 1) (Θ := Θ) R E iX W (by positivity) L0 mb (le_trans (by gcongr) rate)
  obtain ⟨g, r, toward, deep⟩ := deep b nb
  have inner := inner_translate T g (mul_mem mb (near_anti L0 nb)) toward
  have pow : (s + ε) ^ m ≤ δ * (s + 2 * ε) ^ m := by
    grw [← small, ← mul_pow]; gcongr; rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]; nlinarith
  have up := (translate T g (b₀ * b) r).mono_ae (f := fun y => (X y).count (Θ + 1))
      (g := fun y => (s + ε) ^ m + {y | ¬Deep C (e y) ∧ s < φ y}.indicator (fun _ => 1) y) <| by
    filter_upwards [hi (Θ + 1) (by linarith) _ inner, le _ inner] with y hi le
    obtain ⟨x0, x1⟩ := count_mem (Θ + 1 + 1) (x y)
    obtain ⟨e0, e1⟩ := count_mem (Θ + 1) (e y)
    by_cases d : Deep C (e y)
    · grw [hi, (d.small le_rfl).count_le c₁]; simp [d]; positivity
    by_cases l : s < φ y
    · grw [hi, x1, e1]; simp [d, l]; positivity
    · grw [hi, e1, show (x y).count (Θ + 1 + 1) ≤ s + ε by linarith]; simp [l]
  have P : 0 < (s + 2 * ε) ^ m := by positivity
  have low := Y.gauss.mean.mono_ae (f := {y | (e y).lattice = ball 0 ∧ s + 3 * ε < φ y}.indicator fun _ => 1)
      (g := fun y => (X y).count (m + 1) / (s + 2 * ε) ^ m + (φ y + ρ - (x y).count 1) / ε) <| by
    filter_upwards [le _ (inner_gauss T)] with y le
    have a := div_nonneg ((X y).count_nonneg (m + 1)) P.le
    have b := div_nonneg (sub_nonneg.2 (((x y).count_mono (s := 1) (by linarith)).trans le)) ε0.le
    refine Set.indicator_apply_le' (fun ⟨u, l⟩ => ?_) fun _ => add_nonneg a b
    obtain c | c := le_total (s + 2 * ε) ((x y).count 1)
    · exact le_add_of_le_of_nonneg ((one_le_div P).2 (by grw [← lo, c]; simp [Bop.count, u, ← lat_top, -lat_top, lead_lat])) b
    · exact le_add_of_nonneg_of_le a ((one_le_div ε0).2 (by linarith))
  replace remez := (remez r toward.1 toward.2).trans (add_le_add_left (show _ ≤ translate T g (b₀ * b) r fun y => (X y).count (Θ + 1) from
    le_trans (by simpa [length_translate iX.1] using le_length (T.vertex (b₀ * b) r) X (show Θ ≤ Θ + 1 by simp))
      (Weight.mono _ (f := (lenIn Θ (Θ + 1) <| X ·)) fun y => by
        have := len_eq_of_le_right (X y).lattice (ball_le_ball (show Θ ≤ Θ + 1 by simp)) (Within.trans (.of_le (deep_iff.1 (X y).exists_deep.choose_spec)) (by within))
        have k := ((X y).len_sub_len_mem (show Θ ≤ Θ + 1 by simp)).2
        simp only [Bop.len, lenIn] at k ⊢; linarith)) _)
  have η : (2 * ε) ^ m ≤ (s + 2 * ε) ^ m := by gcongr; simpa
  simp only [share, Weight.prob, Weight.map_add, Weight.map_sub, Weight.div_const, Weight.const, Weight.IsMean.mass_eq] at *
  exact low.trans ((add_le_add ((div_le_iff₀ P).2 (by nlinarith : _ ≤ 3 * δ * _)) ((div_le_iff₀ ε0).2 (by linarith : _ ≤ δ * _))).trans (by linarith))

end SteinbergForms.Canonical.Types
