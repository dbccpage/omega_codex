import Gln.GaussianModel.TensorProducts.Hodge.Datum
import Gln.GaussianModel.TensorProducts.Cycles.Defs

noncomputable section
namespace GaussianTensorProducts.Hodge
open Grand Grand.𝔸 Grand.Limit Real Filter Theory

variable {I P ι : Type} {r : I → ℕ} [Fintype I] [Setting I r P] {R Q Q' B w W a : ι → ℝ} {𝒯 : Theory R P} {n : ℕ} {c : P → Chain n} {u v x y : ι → P → ℝ}
  {D : Datum P ι}

def top (Q : ι → ℝ) (i : ι) : P → ℝ := GaussianTensorProducts.baseUpperBound (log (big (Q i)))

theorem log_big_nonneg (q : ℝ) : 0 ≤ log (big q) := log_nonneg (one_le_big q)
theorem le_log_big {l q : ℝ} (h : exp l ≤ q) : l ≤ log (big q) := (le_log_iff_exp_le (big_pos q)).2 (h.trans (le_big q))
theorem top_nonneg (i) (p : P) : 0 ≤ top Q i p := baseUpperBound_nonneg (log_big_nonneg _) p

structure Upright (𝒯 : Theory R P) (u : ι → P → ℝ) : Prop where
  out : ∀ᶠ Q in wide R, 𝒯.Below u (top Q)

namespace Upright
theorem upright_of_idle (h : 𝒯.IsNegligibleAtGoodPlaces u) : Upright 𝒯 u := ⟨.of_forall fun _ => .below_of_isNegligibleAtGoodPlaces h⟩
protected theorem add (h : Upright 𝒯 u) (k : Upright 𝒯 v) : Upright 𝒯 fun i p => u i p + v i p := ⟨(h.1.and k.1).mono fun _ h => h.1.add h.2⟩
protected theorem sub (h : Upright 𝒯 u) (k : Upright 𝒯 v) : Upright 𝒯 fun i p => u i p - v i p := ⟨(h.1.and k.1).mono fun _ h => h.1.sub h.2⟩
protected theorem abs (h : Upright 𝒯 u) : Upright 𝒯 fun i p => |u i p| := ⟨h.1.mono fun _ => .abs⟩
theorem const_mul (h : Upright 𝒯 u) (b : Bounded R a) : Upright 𝒯 fun i p => a i * u i p := ⟨h.1.mono fun _ h => h.const_mul b⟩
theorem of_le (h : Upright 𝒯 v) (l : ∀ i, ∀ p ∈ 𝒯.good i, |u i p| ≤ v i p) : Upright 𝒯 u := ⟨h.1.mono fun _ h => h.of_le l⟩
theorem of_eq (h : Upright 𝒯 v) (l : ∀ i, ∀ p ∈ 𝒯.good i, v i p = u i p) : Upright 𝒯 u := ⟨h.1.mono fun _ h => h.congr l⟩
theorem shrink {𝒮 : Theory R P} (h : Upright 𝒯 u) (l : ∀ i, 𝒮.good i ⊆ 𝒯.good i) : Upright 𝒮 u := ⟨h.1.mono fun _ h => h.shrink l⟩

protected theorem sum {J : Type} [Fintype J] {u : J → ι → P → ℝ} (h : ∀ j, Upright 𝒯 (u j)) : Upright 𝒯 fun i p => ∑ j, u j i p :=
  ⟨(eventually_all.2 (h · |>.1)).mono fun _ h => .sum fun j _ => h j⟩

theorem of_small (b : Negligible R a) (z : ∀ i, 0 ≤ a i) (h : 𝒯.Below v fun _ => majorant) (l : ∀ i, ∀ p ∈ 𝒯.good i, |u i p| ≤ a i * v i p) : Upright 𝒯 u := by
  obtain ⟨M, δ, bM, bδ, size⟩ := h
  refine ⟨.of_forall fun _ => ⟨_, _, .const 0, b.mul_bounded (bM.add bδ.bounded), fun i p m => ?_⟩⟩
  have := z i
  grw [l i p m, le_of_abs_le (size i p m), abs_of_pos (majorant_pos p)]
  linarith
end Upright

structure Obeying (𝒯 : Theory R P) (c : P → Chain n) : Prop where
  sharp : 𝒯.Sharp fun _ => c
  obeys (i) : ∀ p ∈ 𝒯.good i, Obeys (c p) (tau p)

theorem Obeying.z (h : Obeying 𝒯 c) {i p} (m : p ∈ 𝒯.good i) : (c p).z = 0 := z_eq_zero_of_zp_pos (h.sharp.pos i p m).choose_spec

theorem Obeying.sub_le (h : Obeying 𝒯 c) (b : Bounded R B) (one : ∀ i, 1 ≤ B i) : ∃ a : ι → ℝ, Bounded R a ∧ (∀ i, 0 ≤ a i) ∧ ∀ᶠ Q in wide R,
    ∀ i, ∀ p ∈ 𝒯.good i, ∀ {t x}, Thick (c p) (B i)⁻¹ t → Tidy (c p) (B i)⁻¹ x → x - t ≤ a i * ceiling (log (big (Q i))) p :=
  ⟨fun i => 2 * ((n + 1) * B i) ^ (2 * n), by bounded, fun i => by have := one i; positivity,
    (wide_ge (K := fun i => ((n + 1) * B i) ^ n) (by bounded)).mono fun _ l i p m _ _ x y => Hodge.sub_le (h.z m) (h.obeys i p m) (one i) x y
      (ceiling_nonneg (log_big_nonneg _) p) fun _ k => tau_le_ceiling (le_log_big (k.trans (l i))) p⟩

def Round (𝒯 : Theory R P) (c : P → Chain n) (y : ι → P → ℝ) : Prop :=
  ∀ᶠ B in wide R, ∀ i, ∀ p ∈ 𝒯.good i, Thick (c p) (B i)⁻¹ (y i p) ∧ Tidy (c p) (B i)⁻¹ (y i p)

theorem Round.of (a : Width R B) (b : Width R Q) (h : ∀ i, ∀ p ∈ 𝒯.good i, Thick (c p) (B i)⁻¹ (y i p) ∧ Tidy (c p) (Q i)⁻¹ (y i p)) : Round 𝒯 c y := by
  filter_upwards [wide_ge a.bounded, wide_ge b.bounded] with K l k i p m
  exact (h i p m).imp (·.mono (inv_anti₀ (a.pos i) (l i)) le_rfl) (·.mono (inv_anti₀ (b.pos i) (k i)) le_rfl)

theorem exists_wide {q : (ι → ℝ) → Prop} (h : ∀ᶠ Q in wide R, q Q) : ∃ Q, Bounded R Q ∧ (∀ i, 1 ≤ Q i) ∧ q Q :=
  (wide_bounded.and ((wide_ge (.const 1)).and h)).exists

namespace Obeying
variable (h : Obeying 𝒯 c) (hx : Round 𝒯 c x) (hy : Round 𝒯 c y)
include h hx hy

theorem gap : Upright 𝒯 fun i p => x i p - y i p := by
  obtain ⟨B, b, one, hx, hy⟩ := exists_wide (hx.and hy)
  obtain ⟨a, b, z, k⟩ := h.sub_le b one
  refine ⟨k.mono fun Q k => .of_le_mul b fun i p m => le_trans ?_ (mul_le_mul_of_nonneg_left (ceiling_le_baseUpperBound p) (z i))⟩
  exact abs_sub_le_iff.2 ⟨k i p m (hy i p m).1 (hx i p m).2, k i p m (hx i p m).1 (hy i p m).2⟩

protected theorem after (k : Width R w) : Upright 𝒯 fun i p => after (c p) (x i p) (w i) - after (c p) (y i p) (w i) := by
  obtain ⟨B, b, one, ax, ay⟩ := exists_wide (hx.and hy)
  refine ((h.gap hx hy).abs.const_mul ((k.inv.pow n).mul (bounded_crowd (n := n) b k.bounded))).of_le fun i p m => ?_
  have pos := inv_pos.2 (one_pos.trans_le (one i))
  obtain l | l := le_total (x i p) (y i p)
  · obtain ⟨a, b⟩ := (ay i p m).2.after_sub (h.z m) pos (k.pos i) l
    rwa [abs_of_nonneg a, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 l), inv_pow]
  obtain ⟨a, b⟩ := (ax i p m).2.after_sub (h.z m) pos (k.pos i) l
  rwa [abs_sub_comm, abs_of_nonneg a, abs_of_nonneg (sub_nonneg.2 l), inv_pow]

protected theorem early (k : Width R w) : Upright 𝒯 fun i p => early (c p) (x i p) (w i) - early (c p) (y i p) (w i) :=
  ((h.gap hy hx).add ((h.after hy hx k).const_mul (k.bounded.pow n))).of_eq fun i p _ => by
    linarith [G_bell (c := c p) (k.pos i) (x i p), G_bell (c := c p) (k.pos i) (y i p)]

end Obeying

structure LiesInTubes (𝒯 : Theory R P) (c : P → Chain n) (B : ι → ℝ) : Prop extends obeying : Obeying 𝒯 c where
  bounded : Bounded R B
  reaches (i) : ∀ p ∈ 𝒯.good i, ∃ σ, Reaches (B i) (c p) σ

def Clears (n : ℕ) (R B w : ι → ℝ) : Prop := ∀ i, big (R i) * scale n (B i) ≤ w i

theorem Clears.le (h : Clears n R B w) (i) : scale n (B i) ≤ w i := (le_mul_of_one_le_left scale_pos.le (one_le_big _)).trans (h i)
theorem Clears.mono (h : Clears n R B w) (l : ∀ i, w i ≤ W i) : Clears n R B W := fun i => (h i).trans (l i)
theorem wide_clears (n) (b : Bounded R B) : ∀ᶠ Q in wide R, Clears n R B Q := wide_ge (Bounded.self.big.mul (bounded_scale b))

namespace LiesInTubes
variable (t : LiesInTubes 𝒯 c B) (h : IsDatum R c Q D) (l : Clears n R B Q)
include t

theorem width : Width R fun i => scale n (B i) := .of_one_le (bounded_scale t.bounded) fun _ => one_le_scale

include h l

theorem finish_le {i p σ} (m : p ∈ 𝒯.good i) (s : Reaches (B i) (c p) σ) : finish (c p) σ ≤ D.x i p :=
  Clean.le (s.tidy.mono (inv_anti₀ scale_pos (l.le i)) le_rfl) (h.stop.dirty i p (t.z m))

theorem thick {i p} (m : p ∈ 𝒯.good i) : Thick (c p) (scale n (B i))⁻¹ (D.x i p) :=
  let ⟨_, s⟩ := t.reaches i p m; s.thick.mono le_rfl ((sub_le_self _ s.dwell_pos.le).trans (t.finish_le h l m s))

theorem round : Round 𝒯 c D.x := let ⟨_, b, one, k⟩ := h.stop.clean; .of t.width (.of_one_le b one) fun i p m => ⟨t.thick h l m, k i p (t.z m)⟩

end LiesInTubes

variable [NeZero n]

theorem IsDatum.ready (h : IsDatum R c Q D) (o : Obeying 𝒯 c) : ∀ᶠ L in GaussianTensorProducts.wide R, ∀ {𝒮 : Theory R P} {Q'}, 𝒮.good = 𝒯.good →
    (𝒮.HasVerticalGraphs fun i => log (big (L i))) → 𝒮.Good (D.value c) → Bounded R Q' → (∀ i, 0 < Q' i ∧ Q' i + 1 ≤ Q i) → 𝒮.Ready (fun _ => c) Q' D.x := by
  obtain ⟨K, b, one, k⟩ := h.stop.clean
  obtain ⟨a, b, z, le⟩ := o.sub_le (b.max (bounded_scale (n := n) h.level.bounded)) fun i => le_max_of_le_left (one i)
  refine le.mono fun L le 𝒮 Q' e r g b' l => ⟨h.isCut ⟨e ▸ o.sharp.pos, e ▸ o.sharp.six⟩ g b' fun i => (l i).2, ?_, _, r.slim_ceilingFunction.const_mul b z, ?_⟩ <;> rw [e]
  · exact fun i p m => (h.stop.dirty i p (o.z m)).mono (inv_anti₀ (l i).1 (by linarith [l i])) le_rfl
  intro i p m σ s
  linarith [le i p m ((s.mono (B' := Q i) (by linarith [l i])).thick.mono (inv_anti₀ scale_pos (le_max_right ..)) le_rfl)
    (Tidy.mono (k i p (o.z m)) (inv_anti₀ (one_pos.trans_le (one i)) (le_max_left ..)) le_rfl)]

theorem IsDatum.early_size (h : IsDatum R c Q D) (o : Obeying 𝒯 c) (pos : ∀ i, 0 < w i) (l : ∀ i, w i ≤ D.W i) :
    𝒯.Below (fun i p => early (c p) (D.x i p) (w i)) fun _ => majorant := by
  obtain ⟨K, -, one, k⟩ := h.stop.clean
  obtain ⟨H, -, s, e⟩ := h.cvx o.sharp
  have x : 𝒯.Below D.x _ := .of_size h.stop.size
  refine ((((((Below.of_size s).near e).add (x.const_mul h.bK)).sub (.of_size h.size)).const_mul h.height.inv).sub x).of_le fun i p m => ?_
  have t : Tidy _ _ _ := k i p (o.z m)
  have r := inv_pos.2 (one_pos.trans_le (one i))
  have := pos i; have := h.width.pos i
  grw [abs_of_nonneg (t.early_nonneg (o.z m) (pos i)), t.early_le (o.z m) r (pos i) (l i), mul_le_of_le_one_left (t.early_nonneg (o.z m) this)]
  · simp [Datum.value, (h.height.pos i).ne']
  exact exp_le_one_iff.2 (mul_nonpos_of_nonneg_of_nonpos pi_pos.le (sub_nonpos.2 (by gcongr; exact l i)))

theorem IsDatum.after_size (h : IsDatum R c Q D) (o : Obeying 𝒯 c) (k : Width R w) (l : ∀ i, w i ≤ D.W i) :
    𝒯.Below (fun i p => after (c p) (D.x i p) (w i)) fun _ => majorant :=
  ((((Below.of_size (k.size h.stop.chains)).sub (h.early_size o k.pos l)).sub (.of_size h.stop.size)).const_mul (k.inv.pow n)).congr fun _ _ _ => by
    unfold after early; ring

namespace LiesInTubes
variable (t : LiesInTubes 𝒯 c B) (h : IsDatum R c Q D) (l : Clears n R B Q) (hy : Round 𝒯 c y) (k : Width R w) (cw : Clears n R B w)
include t h l hy k cw

protected theorem wide (le : ∀ i, w i ≤ D.W i) : Upright 𝒯 fun i p => after (c p) (y i p) (w i) - after (c p) (D.x i p) (D.W i) := by
  obtain ⟨K, -, one, tidy⟩ := h.stop.clean
  have size := (h.after_size t.obeying (k.mul (a := fun _ => 2⁻¹) ⟨fun _ => inv_pos.2 two_pos, .const _, .const _⟩) fun i => by linarith [le i, k.pos i]).sub
    (h.after_size t.obeying h.width fun _ => le_rfl)
  refine ((t.after hy (t.round h l) k).add (v := fun i p => after (c p) (D.x i p) (w i) - after (c p) (D.x i p) (D.W i))
    (.of_small (negligible_bell fun i => (le_inv_mul_iff₀' scale_pos).2 (cw i)) (fun _ => (exp_pos _).le) size fun i p m => ?_)).of_eq (by simp)
  have a : Tidy _ _ _ := tidy i p (t.z m)
  have r := inv_pos.2 (one_pos.trans_le (one i))
  rw [abs_of_nonneg (sub_nonneg.2 (a.after_anti (t.z m) r (k.pos i) (le i)))]
  exact a.after_sub_le (t.z m) r (t.thick h l m) (inv_pos.2 scale_pos).le (k.pos i) (le i)

theorem narrow : Upright 𝒯 fun i p => early (c p) (y i p) (w i)⁻¹ := by
  choose! σ s using t.reaches
  obtain ⟨K, -, one, tidy⟩ := h.stop.clean
  have r : Round 𝒯 c fun i p => finish (c p) (σ i p) :=
    .of t.width t.width fun i p m => ⟨(s i p m).thick.mono le_rfl (sub_le_self _ (s i p m).dwell_pos.le), (s i p m).tidy⟩
  have small : Negligible R fun i => exp (π * (((scale n (B i))⁻¹ / scale n (B i)) ^ 2 - ((scale n (B i))⁻¹ / (w i)⁻¹) ^ 2)) := negligible_exp fun i => by
    have pos := t.width.pos i
    have a : ((scale n (B i))⁻¹ / scale n (B i)) ^ 2 ≤ 1 :=
      pow_le_one₀ (by positivity) (div_le_one_of_le₀ ((inv_le_one_of_one_le₀ one_le_scale).trans one_le_scale) pos.le)
    have := (le_div_iff₀ scale_pos).2 (cw i)
    have : big (R i) ≤ (w i / scale n (B i)) ^ 2 - 1 := by nlinarith [two_le_big (R i)]
    grw [inv_div_inv, a]
    nlinarith [two_le_pi, big_pos (R i)]
  refine ((t.early hy r k.symm).add (v := fun i p => early (c p) (finish (c p) (σ i p)) (w i)⁻¹)
    (.of_small small (fun _ => (exp_pos _).le) (h.early_size t.obeying t.width.pos (l.mono h.wide).le) fun i p m => ?_)).of_eq (by simp)
  grw [abs_of_nonneg ((s i p m).tidy.early_nonneg (t.z m) (k.symm.pos i)),
    (s i p m).tidy.early_le (W := scale n (B i)) (t.z m) (inv_pos.2 scale_pos) (k.symm.pos i) ((inv_le_one_of_one_le₀ (one_le_scale.trans (cw.le i))).trans one_le_scale),
    Tidy.early_mono (tidy i p (t.z m)) (t.z m) (inv_pos.2 (one_pos.trans_le (one i))) scale_pos (t.finish_le h l m (s i p m))]

end LiesInTubes

def Datum.error (D : Datum P ι) (c : P → Chain n) (y : ι → P → ℝ) (w : ι → ℝ) (i : ι) (p : P) : ℝ :=
  D.value c i p - D.unit c i p + D.K i * y i p + D.mass n i * after (c p) (y i p) (w i)

theorem IsDatum.error_eq (h : IsDatum R c Q D) (i p) :
    D.error c y w i p = D.mass n i * (after (c p) (y i p) (w i) - after (c p) (D.x i p) (D.W i)) - D.K i * (D.x i p - y i p) := by
  rw [Datum.error, Datum.value, Datum.unit, Datum.mass, G_bell (h.width.pos i) (D.x i p)]; ring

theorem IsDatum.bounded_mass (h : IsDatum R c Q D) : Bounded R (D.mass n) := h.height.bounded.mul (h.width.bounded.pow n)
theorem IsDatum.mass_pos (h : IsDatum R c Q D) (i) : 0 < D.mass n i := mul_pos (h.height.pos i) (pow_pos (h.width.pos i) n)

theorem LiesInTubes.error (t : LiesInTubes 𝒯 c B) (h : IsDatum R c Q D) (l : Clears n R B Q) (hy : Round 𝒯 c y) (k : Width R w) (cw : Clears n R B w)
    (le : ∀ i, w i ≤ D.W i) : Upright 𝒯 (D.error c y w) :=
  (((t.wide h l hy k cw le).const_mul h.bounded_mass).sub ((t.gap (t.round h l) hy).const_mul h.bK)).of_eq fun _ _ _ => (h.error_eq ..).symm

theorem IsDatum.error_le (h : IsDatum R c Q D) (o : Obeying 𝒯 c) (hy : Round 𝒯 c y) (le : ∀ i, D.W i ≤ w i) :
    ∃ v, Upright 𝒯 v ∧ ∀ i, ∀ p ∈ 𝒯.good i, D.error c y w i p ≤ D.K i * exp π * early (c p) (y i p) (Q i)⁻¹ + v i p := by
  obtain ⟨K, bK, k1, tidy⟩ := h.stop.clean
  obtain ⟨B, bB, b1, a⟩ := exists_wide hy
  have later : Round 𝒯 c fun i p => max (D.x i p) (y i p) := by
    filter_upwards [hy, wide_ge bK] with L a l i p m
    exact ⟨(a i p m).1.mono le_rfl (le_max_right ..), max_rec' _ (Tidy.mono (tidy i p (o.z m)) (inv_anti₀ (one_pos.trans_le (k1 i)) (l i)) le_rfl) (a i p m).2⟩
  obtain ⟨L, -, l1, b⟩ := exists_wide later
  refine ⟨_, (o.after hy later h.width).const_mul h.bounded_mass, fun i p m => ?_⟩
  have r := inv_pos.2 (one_pos.trans_le (b1 i))
  have x := (a i p m).2.after_anti (o.z m) r (h.width.pos i) (le i)
  have x' := ((b i p m).2.after_sub (o.z m) (inv_pos.2 (one_pos.trans_le (l1 i))) (h.width.pos i) (le_max_left ..)).1
  have age : y i p - D.x i p ≤ exp π * early (c p) (y i p) (Q i)⁻¹ := by
    obtain l | l := le_or_gt (y i p) (D.x i p)
    · exact (sub_nonpos.2 l).trans (mul_nonneg (exp_pos _).le ((a i p m).2.early_nonneg (o.z m) (h.level.symm.pos i)))
    obtain ⟨u, mem, ne, short⟩ := h.stop.dirty i p (o.z m) ((a i p m).2 _ l).1
    exact (a i p m).2.age_le (o.z m) r (h.level.symm.pos i) mem ne short
  rw [h.error_eq]
  nlinarith [h.nonneg i, h.mass_pos i]

end GaussianTensorProducts.Hodge
