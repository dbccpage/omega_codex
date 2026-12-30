import Gln.GaussianModel.RankTwo.TameSystems.Basic
import Gln.GaussianModel.MaassForms.Variety.Roof.Main
import Gln.GaussianModel.MaassForms.Variety.RiemannRoch.LineBundles

namespace RankTwoForms.Descent
open GaussianFoundations GaussianFoundations.Galois Maass Varieties Roofs Filter Topology Real
variable {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] [∀ n, Complete (Ω n)] {𝓕 : Varieties Ω (Fin 2)} {X Y V B M G H : ∀ n, Sys (Ω n)}
  {j : I → ℕ} {σ s τ θ ε a b : ℝ} {m : ℕ}

theorem hull_le_mul (y : 𝓕.Over Y) (x : 𝓕.Over X) (l : 0 ≤ a) : 𝓕.hull X a ≤ 𝓕.hull (Y * X) a :=
  mul_comm X Y ▸ (covers_mul x y).hull_le (x.mul y) x l

theorem hull_tail_of_cuts (g : 𝓕.IsCut V j σ G Y) (h : 𝓕.IsCut V j s H Y) (t : 𝓕.Timed V j τ) (p : 0 < σ) (l : σ ≤ s)
    (sub : ∀ᶠ n in 𝓕.𝒰, (G n).IsSub (𝓕.const n) (H n)) (b0 : 0 ≤ b) (le : b ≤ a) (full : a ≤ 𝓕.hull G a) (big : θ * exp (-τ) ≤ σ) :
    θ * (a - b) ≤ 𝓕.hull H a - 𝓕.hull H b := by
  have q := p.trans_le l
  have x := g.over_left p
  have y := h.over_left q
  have := hullOver_tail (s := .univ) y sub ((g.share.div h.share q.ne').congr' (Eventually.mono g.over fun n x => div_div_div_cancel_right₀ x.pos.ne' ..)) b0 le
  simp only [hullOver_univ, x, y, b0, b0.trans le, div_mul_eq_mul_div, div_le_iff₀' q] at this
  refine le_of_mul_le_mul_left ?_ (exp_pos (-τ))
  nlinarith [price_hull_le_parameter₂ x b0, hull_mono y b0 le, h.share_le t]

theorem hull_of_two_cuts (c : 𝓕.HasCut V j (σ * exp (-τ)) Y) (d : 𝓕.HasCut V j ((1 - θ) * exp (-τ)) B) (t : 𝓕.Timed V j τ) (o : 𝓕.Over M)
    (s0 : 0 < σ) (t1 : θ < 1) (lt : m < τ) (e : θ + τ / (τ - m) ^ 2 < ε) (b0 : 0 ≤ b) (le : b ≤ a) (lo : b ≤ 𝓕.hull (Y * (V ^ m * M)) b)
    (hi : a ≤ 𝓕.hull (B * (V ^ m * M)) a) : σ * (a - b) + (1 - θ) * b ≤ 𝓕.hull (Y * B * M) a + ε * a := by
  obtain ⟨s, C, hs, c⟩ := c
  obtain ⟨p, P, hp, d⟩ := d
  have s0 := (mul_pos s0 (exp_pos _)).trans_le hs
  have p0 := (mul_pos (sub_pos.2 t1) (exp_pos _)).trans_le hp
  have u := (t.over.pow m).mul o
  have c' := c.mul_right d.over
  have d' := mul_comm B Y ▸ d.mul_right c.over
  obtain ⟨r, R, cut, sr, pr, sub⟩ := c'.sup d'
  have r0 := s0.trans_le sr
  have high := hull_tail_of_cuts (c'.mul_right u) (cut.mul_right u) t s0 sr ((sub.and u).mono fun _ h => h.1.1.mul_right h.2.source) b0 le
    (by rw [mul_assoc]; exact hi.trans (hull_le_mul (c.over_left s0) (d.over.mul u) (b0.trans le))) hs
  have low := hull_tail_of_cuts (d'.mul_right u) (cut.mul_right u) t p0 pr ((sub.and u).mono fun _ h => h.1.2.mul_right h.2.source) le_rfl b0
    (by rw [mul_assoc]; exact lo.trans (hull_le_mul (d.over_left p0) (c.over.mul u) b0)) hp
  have := Growth.hull_le_of_covers (cut.covers (ε := ε) t r0 lt (by
    have := hp.trans pr; rw [exp_neg, mul_inv_le_iff₀ (exp_pos _)] at this; linarith)) cut.over ((cut.over_left r0).mul (t.over.pow m)) o (b0.trans le)
  rw [show (fun n => R n * V n ^ m) * M = R * (V ^ m * M) from mul_assoc R (V ^ m) M] at this
  linarith [hull_nonneg ((cut.over_left r0).mul u) le_rfl]

def iteratedSlowFilter (l : Filter I) [Unbounded l] : Filter (I → ℕ) where
  sets := {s | ∀ᶠ k in slow l, ∃ᶠ k' in slow l, ∀ᶠ m in slow l, k * k' * m ∈ s}
  univ_sets := Eventually.of_forall (f := slow l) fun _ => .of_forall fun _ => univ_mem
  sets_of_superset h s := h.out.mono fun _ h => h.mono fun _ h => h.mono fun _ h => s h
  inter_sets p q := (p.out.and (slow_mul q.out)).mono fun _ ⟨p, q⟩ => frequently_slow_of_mul ((p.and_eventually q).mono fun _ ⟨p, q⟩ =>
    (q.and_eventually (slow_mul p)).mono fun _ ⟨q, p⟩ => by simpa only [mul_assoc, Set.mem_inter_iff] using p.and q)

instance (l : Filter I) [Unbounded l] : (iteratedSlowFilter l).NeBot := forall_mem_nonempty_iff_neBot.1 fun _ h =>
  let ⟨_, h⟩ := Eventually.exists (f := slow l) h; let ⟨_, h⟩ := h.exists; let ⟨_, h⟩ := h.exists; ⟨_, h⟩

theorem iteratedSlowFilter_of_slow {l : Filter I} [Unbounded l] {P : (I → ℕ) → Prop} (h : ∀ᶠ k in slow l, P k) : ∀ᶠ k in iteratedSlowFilter l, P k :=
  (slow_mul (slow_mul h)).mono fun _ h => h.frequently

variable (𝓕) in
def Divides (c Λ : ℝ) (X Y : ∀ n, Sys (Ω n)) : Prop := ∀ᶠ τ : ℕ in atTop, ∀ᶠ k in iteratedSlowFilter (𝓕.𝒰 : Filter I), letI 𝓖 := 𝓕.scale k
  ∃ j, 𝓖.Timed (bundle k X) j τ ∧ ∀ δ > 0, ∃ Z a s C, 𝓖.Even Z a ∧ (∀ i, a i ≤ δ) ∧ 𝓖.IsCut (bundle k X) j s C (bundle k Y ^ τ * Z) ∧
    τ ^ 2 * c * exp (-τ) ≤ s * 𝓖.hull C (τ ^ 2 * Λ)

theorem hull_bundle {ξ} (x : 𝓕.Rational X) (e : 𝓕.cls X = τ • ξ) :
    ∀ᶠ k in 𝓕.slow, ∀ Λ, 0 ≤ Λ → (𝓕.scale k).hull (bundle k X) Λ = min (τ ^ 2 * 𝓕.vol ξ) Λ := by
  have := hull_slow x
  rwa [volume_eq_vol (.cls _), e, vol_smul] at this

@[fun_prop] theorem continuous_vol : Continuous 𝓕.vol := by
  simp only [funext vol_eq_dot]
  exact (continuous_dot.comp (continuous_id.prodMk continuous_id)).div_const 2

theorem Divides.vol_le (h : Divides 𝓕 a b X Y) (a0 : 0 < a) (l0 : 0 < b) (x : 𝓕.Rational X) (y : 𝓕.Rational Y) {μ} (nef : Nef μ) :
    𝓕.vol (𝓕.cls X + (𝓕.cls X + μ)) ≤ 𝓕.vol (𝓕.cls Y + (𝓕.cls X + μ)) := by
  obtain ⟨σ, s0, rfl⟩ : ∃ σ > 0, σ * b = a := ⟨_, div_pos a0 l0, div_mul_cancel₀ _ l0.ne'⟩
  obtain ⟨M, o, rfl⟩ := nef.exists_cls
  obtain ⟨W, w⟩ := exists_box 𝓕 (a := fun _ => 1) (by simp)
  obtain ⟨α, deg⟩ := Finite.exists_le (𝓕.deg X)
  have r := w.even.rational
  by_contra! lt
  let c := cutConst 2 * α ^ 2
  let v (Y) (δ : ℝ) := 𝓕.vol (𝓕.cls Y + ((1 - δ) • 𝓕.cls X + 𝓕.cls M))
  have : ∀ᶠ δ in 𝓝 0, c * δ < 1 ∧ α * δ ^ 2 < 1 ∧ v Y δ < v X δ ∧
      𝓕.vol (𝓕.cls Y + δ • 𝓕.rulings + (𝓕.cls X + 𝓕.cls M)) + δ + (c + 2) * δ * v X δ < σ * (v X δ - v Y δ) + (1 - c * δ) * v Y δ := by
    simp only [eventually_and]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> exact ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by simp [v, lt, s0])
  obtain ⟨n, ⟨small, wide, lt, bad⟩, h⟩ := ((tendsto_one_div_add_atTop_nhds_zero_nat.eventually this).and
    (((tendsto_pow_atTop three_ne_zero).comp (tendsto_add_atTop_nat 1)).eventually h)).exists
  set δ : ℝ := 1 / (n + 1)
  let τ := (n + 1) ^ 3
  let i := (n + 1) ^ 2
  have full {Y} (y : 𝓕.Rational Y) := hull_bundle (τ := τ) (ξ := 𝓕.cls Y + ((1 - δ) • 𝓕.cls X + 𝓕.cls M)) ((y.pow τ).mul ((x.pow (i * n)).mul (o.pow τ))) (by
    simp (maxDischargeDepth := 4) only [cls_mul, cls_pow, Rational.mul, Rational.pow, x, y, o, τ, i, δ]; match_scalars <;> field_simp; ring)
  have few := hull_bundle (τ := τ) (ξ := 𝓕.cls Y + δ • 𝓕.rulings + (𝓕.cls X + 𝓕.cls M)) (((y.pow τ).mul (r.pow i)).mul ((x.pow τ).mul (o.pow τ))) (by
    simp (maxDischargeDepth := 4) only [cls_mul, cls_pow, Rational.mul, Rational.pow, x, y, o, r, cls_box w, τ, i, δ]; match_scalars <;> field_simp)
  obtain ⟨k, ⟨j, t, h⟩, lo, hi, few, lx, box⟩ := (h.and (iteratedSlowFilter_of_slow ((full y).and ((full x).and (few.and ((lifts x).and w.slow)))))).exists
  have p {Y} (y : 𝓕.Rational Y) (m : ℕ) : (𝓕.scale k).Over (bundle k Y ^ m) := (y.over.pows k).pow m
  simp only [map_mul, map_pow] at lo hi few
  have b0 : 0 ≤ τ ^ 2 * v Y δ := mul_nonneg (sq_nonneg _) (Growth.vol_nonneg ((Nef.cls _).add (((Nef.cls _).smul
    (sub_nonneg.2 (div_le_one_of_le₀ (by simp) (by positivity)))).add nef)))
  have le : τ ^ 2 * v Y δ ≤ τ ^ 2 * v X δ := by gcongr
  have a0 := b0.trans le
  obtain ⟨O, base, cut⟩ := exists_base_cuts (W := bundle k W) box one_pos lx.even deg
  replace cut := cut (i := i) t (by positivity) (by simpa [i, δ, mul_inv_le_iff₀ (show (0 : ℝ) < (n + 1) ^ 2 by positivity)] using wide.le)
  have all := ((p y τ).mul (p r i)).mul ((p x τ).mul (p o τ))
  obtain ⟨η, e0, near⟩ := hull_mul_le (all.mul base.even.over) a0 (ε := τ ^ 2 * δ) (by positivity)
  obtain ⟨Z, _, s, C, z, d, h, big⟩ := h η e0
  replace big := (le_of_cut h t (by positivity) (mul_pos (by positivity : (0 : ℝ) < τ ^ 2) (mul_pos s0 l0)) big).2.1
  replace h := h.hasCut.mono (σ' := σ * exp (-τ)) (le_of_mul_le_mul_left (a := τ ^ 2 * b) (by simp only [Function.comp] at big; linarith) (by positivity))
  replace near := near Z z.rational (z.deg_eq ▸ d)
  rw [hull_mul_zero all base.even a0, few _ a0] at near
  have := hull_of_two_cuts (θ := c * δ) (ε := (c + 2) * δ) (m := i * n) h (cut.mono (le_of_eq (by simp [c, δ, i, τ]; field_simp))) t (p o τ) s0 small
    (by simp only [τ, i]; push_cast; rw [pow_succ _ 2]; gcongr; simp) (by
      simp only [τ, i]; push_cast
      rw [show (n + 1 : ℝ) ^ 3 / ((n + 1) ^ 3 - (n + 1) ^ 2 * n) ^ 2 = δ by simp only [δ]; field_simp; simp]
      linarith [show 0 < δ by positivity]) b0 le
    (by rw [mul_comm _ Z, mul_assoc]; exact ((lo _ b0).trans (min_self _)).ge.trans (hull_le_mul z.over ((p y _).mul ((p x _).mul (p o _))) b0))
    (by rw [Nat.floor_natCast, mul_assoc]; exact ((hi _ a0).trans (min_self _)).ge.trans (hull_le_mul (base.even.over.mul (p r _)) ((p x _).mul ((p x _).mul (p o _))) a0))
  rw [Nat.floor_natCast, show bundle k Y ^ _ * Z * _ * _ = bundle k Y ^ τ * bundle k W ^ i * (bundle k X ^ τ * bundle k M ^ τ) * O * Z by simp only [Function.comp, τ]; grind] at this
  grw [near, min_le_left] at this
  linarith [mul_lt_mul_of_pos_left bad (show (0 : ℝ) < τ ^ 2 by positivity)]

theorem le_of_forall_nat_mul (h : ∀ n : ℕ, n * a ≤ n * b + s) : a ≤ b := by
  by_contra! lt
  obtain ⟨n, l⟩ := exists_lt_nsmul (sub_pos.2 lt) s
  linarith [h n, nsmul_eq_mul n (a - b)]

theorem Divides.numLe (h : Divides 𝓕 σ b X Y) (s0 : 0 < σ) (l0 : 0 < b) (x : 𝓕.Rational X) (y : 𝓕.Rational Y) : 𝓕.cls X ≼ 𝓕.cls Y := fun α a =>
  le_of_forall_nat_mul (s := 𝓕.vol (𝓕.cls Y + 𝓕.cls X) - 𝓕.vol (𝓕.cls X + 𝓕.cls X)) fun n => by
    have := h.vol_le s0 l0 x y (a.smul n.cast_nonneg)
    simp only [vol_eq_dot, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, dot_comm (𝓕.cls _) α] at this ⊢
    linarith

end RankTwoForms.Descent
