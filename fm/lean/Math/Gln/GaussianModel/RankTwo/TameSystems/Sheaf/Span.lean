import Gln.GaussianModel.RankTwo.TameSystems.Sheaf.Basic
import Gln.GaussianModel.RankTwo.TameSystems.Sheaf.SpanOverField
import Gln.GaussianModel.MaassForms.Variety.RiemannRoch.Main

namespace Maass.Varieties
open GaussianFoundations GaussianFoundations.Galois Filter Topology
noncomputable section

variable {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] [∀ n, Complete (Ω n)] {𝓕 : Varieties Ω (Fin 2)}
  {W B Y : ∀ n, (Ω n).Sub Unit} {G T K P R V : ∀ n, Sys (Ω n)} {u : I → ℝ} {j : I → ℕ} {a : Fin 2 → ℝ} {ξ : 𝓕.Cl} {e σ θ τ C : ℝ}

open Growth (HasRoots IsLine)
open Printed.Sheaves (HasClass)
open Real (exp)

theorem Sheaf.hull_box {Λ} (b : 𝓕.Box V a) (l : 0 ≤ Λ) : 𝓕.hull V Λ = min (𝓕.vol (𝓕.cls V)) Λ := by
  simp [b.hull_eq l, b.cls_eq, vol_eq_dot, dot_ruling, degree_ruling, mul_comm]

variable (𝓕) in
theorem exists_box_line (p : ∀ i, 0 ≤ a i) : ∃ V, 𝓕.Box V a ∧ IsLine 𝓕 V := by
  choose V v using fun i => Growth.exists_hasRoots 𝓕 (a := Pi.single i (a i)) fun j => by have := p i; rw [Pi.single_apply]; positivity
  have b : 𝓕.Box (∏ i, V i) a := box_of_factors (v · |>.even) (by simp)
  exact ⟨_, b, (HasRoots.prod v _).isLine fun _ => Sheaf.hull_box b⟩

namespace Sheaf

def Spanned {Ω : Lin} [Tensor Ω] (k F : SubField Ω) (K : Sys Ω) (W B Y X : Ω.Sub Unit) (r e ε : ℝ) : Prop :=
  F X ∧ B ≤ X ∧ X ≤ W ∧ Below k F (sys W X) K ∧ |exc W X - r| ≤ ε * exc W B ∧ exc X Y ≤ e + 2 * (ε * exc W B)

variable {e : I → ℝ} (kw : ∀ n, 𝓕.const n (W n)) (lo : B ≤ Y) (hi : Y ≤ W)
include kw lo hi

theorem exists_cut (cut : 𝓕.HasCut V j ((1 - θ) * exp (-τ)) P) (time : 𝓕.Timed V j τ) (r : 𝓕.Over R) (θ0 : 0 < θ) (θ1 : 2 * θ < 1) (θC : 6 * θ * C ≤ 1)
    (share : ∀ᶠ n in 𝓕.𝒰, (P n).rank * exc (W n) (B n) ≤ C * (R n).rank) (h : ∀ᶠ n in 𝓕.𝒰, Twisted (e n) (P n) (R n) (W n) (B n) (Y n)) :
    ∃ σ K, 𝓕.IsCut V j σ K R ∧ (1 - 6 * θ * C) * (1 - θ) * exp (-τ) ≤ σ ∧
      ∀ᶠ n in 𝓕.𝒰, ∃ X, Spanned (𝓕.const n) (𝓕.field n) (K n) (W n) (B n) (Y n) X ((R n).rank / (P n).rank) (e n) (6 * θ) := by
  obtain ⟨s, X, le, cut⟩ := cut
  have x0 := Real.exp_pos (-τ)
  have s0 : 0 < s := lt_of_lt_of_le (mul_pos (by linarith) x0) le
  obtain ⟨η, η0, zero, c⟩ := exists_slow_pos cut.cut
  obtain ⟨σ, K, c, y⟩ := r.exists_isCut (V := V) (j := j) (η := fun n => η n * C) (P := fun n K =>
    (1 - 6 * θ * C) * ((X n).rank / (P n).rank) * (R n).rank ≤ K.rank ∧
      ∃ X, Spanned (𝓕.const n) (𝓕.field n) K (W n) (B n) (Y n) X ((R n).rank / (P n).rank) (e n) (6 * θ)) (by
    filter_upwards [h, cut.over, r, time.over, c, share, cut.share.eventually_const_lt s0, zero.eventually_lt (cut.share.const_mul (2 * θ)) (by positivity),
      (time.tendsto_pow.sub cut.share).abs.eventually_lt (cut.share.const_mul (2 * θ)) (by
        rw [abs_of_nonneg (sub_nonneg.2 (cut.share_le time))]
        linarith [mul_le_mul_of_nonneg_left le θ0.le, mul_lt_mul_of_pos_left θ1 (mul_pos θ0 x0)])] with n h p r v c share pos a b
    obtain ⟨K, Z, c, l, z⟩ := h.cut (𝓕.term n).rich (𝓕.term n).swaps (𝓕.term n).le p r (kw n) (lo n) (hi n) v.source c (η0 n).le pos rfl b.le a.le share
    rw [show 6 * θ = 3 * (2 * θ) by ring]
    exact ⟨K, c, l, Z, z⟩) (by simpa using zero.mul_const C)
  exact ⟨σ, K, c, le_trans (by rw [mul_assoc]; gcongr) <|
    le_of_tendsto_of_tendsto (cut.share.const_mul (1 - 6 * θ * C)) c.share ((y.and r).mono fun n h => (le_div_iff₀ h.2.pos).2 h.1.1), y.mono fun _ h => h.2⟩

theorem untwist (g : HasRoots 𝓕 G a) (t : 𝓕.Over T) (r : 𝓕.Rational R) (share : ∀ᶠ n in 𝓕.𝒰, (T n * G n).rank * exc (W n) (B n) ≤ C * (R n).rank)
    (h : ∀ᶠ n in 𝓕.𝒰, Twisted (e n) (T n * G n) (R n) (W n) (B n) (Y n)) : ∃ K ε, 𝓕.Rational K ∧ 𝓕.cls K + 𝓕.cls G ≤ 𝓕.cls R ∧ Tendsto ε 𝓕.𝒰 (𝓝 0) ∧
      ∀ᶠ n in 𝓕.𝒰, ∃ X, Spanned (𝓕.const n) (𝓕.field n) (K n) (W n) (B n) (Y n) X ((R n).rank / (T n * G n).rank) (e n) (ε n) := by
  have step (ε : ℝ) (ε0 : 0 < ε) : ∃ K U Z, (𝓕.Rational K ∧ ∀ i, 𝓕.deg K i ≤ 2 * 𝓕.deg R i + ε) ∧ (𝓕.Rational U ∧ ∀ i, 𝓕.deg U i ≤ 0 + ε) ∧ 𝓕.Over Z ∧
      ∀ᶠ n in 𝓕.𝒰, (∃ X, Spanned (𝓕.const n) (𝓕.field n) (K n) (W n) (B n) (Y n) X ((R n).rank / (T n * G n).rank) (e n) ε) ∧
        Sys.Covers (𝓕.const n) ε (R n * U n) (K n * G n * Z n) := by
    obtain ⟨θ, θ0, half, e₁, e₂, e₃, e₄⟩ := (show ∀ᶠ θ in 𝓝 0, 1 < 2 * ((1 - 6 * θ * C) * (1 - θ)) ∧ 1 - (1 - 6 * θ * C) * (1 - θ) + θ < ε ∧
        6 * θ < ε ∧ 2 * θ < 1 ∧ 6 * θ * C < 1 by
      repeat' apply Eventually.and
      all_goals exact ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by simp [ε0])).exists_gt
    obtain ⟨S, U, V, Z, j, τ, m, s, u, deg, v, z, eq, time, lt, long, cut⟩ := g.exists_cut θ0
    replace cut := cut.mul_right t
    rw [show S * G * T = T * G * S by ac_rfl] at cut
    obtain ⟨σ, K, cut, le, x⟩ := exists_cut kw lo hi cut time (r.mul s).over θ0 e₃ e₄.le
      (share.mono fun n h => by simp only [Pi.mul_apply, Sys.rank_mul _ (S n)]; linarith [mul_le_mul_of_nonneg_right h (S n).rank_nonneg])
      (h.mono fun n h => h.mul (S n))
    replace half : exp (-τ) ≤ 2 * σ := by linarith [mul_lt_mul_of_pos_right half (Real.exp_pos (-τ))]
    have σ0 : 0 < σ := by linarith [Real.exp_pos (-τ)]
    refine ⟨K, S * U, Z, ⟨cut.rational σ0 (r.mul s), fun i => ?_⟩, ⟨s.mul u, fun i => by linarith [deg_mul s u i, deg i]⟩, z, ?_⟩
    · refine ((Growth.deg_cut cut time σ0 (r.mul s) v i).trans (show _ ≤ 2 * 𝓕.deg (R * S) i from (div_le_iff₀ σ0).2 ?_)).trans ?_
      · linarith [mul_le_mul_of_nonneg_right half (deg_nonneg (𝓕 := 𝓕) (R * S) i)]
      · linarith [deg_mul r s i, deg i]
    rw [Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos _)] at le
    filter_upwards [x, cut.covers (ε := ε) time σ0 lt (by linarith), u.over, s.over] with n ⟨X, f, l₁, l₂, b, p, q⟩ c u s
    simp only [Pi.mul_apply, Sys.rank_mul _ (S n), mul_div_mul_right _ _ s.pos.ne'] at p
    have := mul_le_mul_of_nonneg_right e₂.le (exc_nonneg (W n) (B n))
    refine ⟨⟨X, f, l₁, l₂, b, p.trans this, by linarith⟩, fun N o Λ l => ?_⟩
    have eq : V n ^ m * U n = G n * Z n := congrFun eq n
    rw [mul_assoc (K n), ← eq]
    simpa only [Pi.mul_apply, mul_assoc] using c _ (u.top.mul o) Λ l
  choose K U Z y u z h using fun j : ℕ => step (1 / (j + 1)) (by positivity)
  obtain ⟨k, ⟨y, -⟩, ⟨u, null⟩, h, top⟩ := ((Printed.Sheaves.rational_diagonal (.of_forall y)).and <| (Printed.Sheaves.rational_diagonal (.of_forall u)).and <|
    (slow_of_eventually (.of_forall fun j => (z j).and (h j))).and slow_tendsto).exists
  have zero := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp top
  have c : 𝓕.Covers (R * fun n => U (k n) n) ((fun n => K (k n) n) * G * fun n => Z (k n) n) := fun ε e => by
    filter_upwards [h, zero.eventually_le_const e] with n h using h.2.2.mono
  have x := y.mul g.even.rational
  refine ⟨_, _, y, ?_, zero, h.mono fun _ h => h.2.1⟩
  simpa only [cls_mul y g.even.rational, cls_mul r u, cls_eq_zero fun i => (null i).antisymm (deg_nonneg _ i), add_zero]
    using (c.trans (covers_mul x.over (h.mono fun _ h => h.1))).cls_le (r.mul u) x

omit kw lo hi in
theorem cls_below (k : 𝓕.Rational K) (o : 𝓕.Over P) (h : ∀ᶠ n in 𝓕.𝒰, Below (𝓕.const n) (𝓕.field n) (P n) (K n)) : 𝓕.Rational P ∧ 𝓕.cls P ≤ 𝓕.cls K := by
  have r := (o.rational fun i Λ => le_trans (le_of_tendsto_of_tendsto (o.tendsto_tilt i Λ.cast_nonneg) (k.over.tendsto_tilt i Λ.cast_nonneg)
    (h.mono fun n h => div_le_div_of_nonneg_right (h.2 _ _ (mul_unit_nonneg_for_price 𝓕 Λ.cast_nonneg n)) (𝓕.unit_pos n).le)) (k.tilt_le i Λ)).1
  exact ⟨r, Covers.cls_le (fun ε e => h.mono fun _ h => h.1.mono e.le) k r⟩

end Sheaf

theorem exists_span_in (h : HasClass 𝓕 u W B ξ) (lo : B ≤ Y) (hi : Y ≤ W) (g : HasRoots 𝓕 G a) (t : 𝓕.Rational T)
    (v : ∀ᶠ n in 𝓕.𝒰, Sys.Valued (𝓕.const n) (e * u n) (T n * G n) (K n) (W n) (B n) (Y n))
    (share : Tendsto (fun n => (K n).rank / (T n * G n).rank / u n) 𝓕.𝒰 (𝓝 σ)) :
    ∃ X η, HasClass 𝓕 u W X η ∧ B ≤ X ∧ X ≤ W ∧ Printed.Sheaves.corank 𝓕 u W X = Printed.Sheaves.corank 𝓕 u W B - σ ∧
      (∃ ρ ≤ e, Tendsto (fun n => exc (X n) (Y n) / u n) 𝓕.𝒰 (𝓝 ρ)) ∧
      η + σ • 𝓕.cls K ≤ ξ + σ • 𝓕.cls G + Printed.Sheaves.corank 𝓕 u W B • 𝓕.cls T := by
  have w0 := h.nonneg
  obtain ⟨⟨u0, kw, fb, tw⟩, rb, rfl⟩ := h
  generalize Printed.Sheaves.corank 𝓕 u W B = w at *
  have p := t.mul g.even.rational
  obtain ⟨M, m⟩ := skolem.1 (v.mono fun n v => Sheaf.twisted v (lo n) (hi n))
  obtain ⟨E, m⟩ := skolem.1 m
  obtain ⟨C, m⟩ := skolem.1 m
  simp only [eventually_and (p := fun n => _ = _), eventually_and (p := fun n => _ ∧ _)] at m
  obtain ⟨c, whole, part, tw'⟩ := m
  have ranks : ∀ᶠ n in 𝓕.𝒰, 0 < (T n * G n).rank ∧ exc (M n) (E n) = (T n * G n).rank * exc (W n) (B n) ∧ exc (C n) (E n) = (K n).rank := by
    filter_upwards [p.over, whole, part] with n p a b using ⟨p.pos, by simpa using congrArg Sys.rank a, by simpa using congrArg Sys.rank b⟩
  set R := fun n => sys (M n) (E n ⊔ C n) with eR
  have tr : Tendsto (fun n => (R n).rank / (T n * G n).rank / u n) 𝓕.𝒰 (𝓝 (w - σ)) := (tw.sub share).congr' (by
    filter_upwards [ranks, c] with n ⟨p, a, b⟩ c
    rw [eR, Sys.rank_sys, Hulls.exc_sup_eq_sub_of_le c.2, a, b]; field_simp)
  have σ0 : 0 ≤ σ := ge_of_tendsto' share fun n => div_nonneg (div_nonneg (Sys.rank_nonneg _) (Sys.rank_nonneg _)) (u0 n).le
  have σw : 0 ≤ w - σ := ge_of_tendsto' tr fun n => div_nonneg (div_nonneg (Sys.rank_nonneg _) (Sys.rank_nonneg _)) (u0 n).le
  obtain ⟨r, pieces⟩ : (σ < w → 𝓕.Rational R) ∧ σ • 𝓕.cls K + (w - σ) • 𝓕.cls R ≤ w • (𝓕.cls T + 𝓕.cls G + 𝓕.cls (Printed.Sheaves.system W B)) := by
    obtain rfl | w0 := w0.eq_or_lt
    · simp [show σ = 0 by linarith]
    have x : 𝓕.Rational fun n => sys (M n) (E n) := (p.mul (rb w0)).congr (whole.mono fun _ => .symm)
    have s : Tendsto (fun n => exc (C n) (E n) / exc (M n) (E n)) 𝓕.𝒰 (𝓝 (σ / w)) := (share.div tw w0.ne').congr' (by
      filter_upwards [ranks] with n ⟨p, a, b⟩
      rw [a, b, Pi.div_apply, div_div_div_cancel_right₀ (u0 n).ne', div_div])
    refine ⟨fun l => (x.pieces c s).2.1 ((div_lt_one w0).2 l), ?_⟩
    have := smul_le_smul_of_nonneg_left (cls_pieces x c s) w0.le
    rwa [cls_congr part, cls_congr (Y := T * G * Printed.Sheaves.system W B) whole, cls_mul p (rb w0), cls_mul t g.even.rational, smul_add, smul_smul,
      smul_smul, mul_sub, mul_one, mul_div_cancel₀ _ w0.ne'] at this
  suffices ∃ X : ∀ n, (Ω n).Sub Unit, (∀ n, 𝓕.field n (X n) ∧ B n ≤ X n ∧ X n ≤ W n) ∧ Tendsto (fun n => exc (W n) (X n) / u n) 𝓕.𝒰 (𝓝 (w - σ)) ∧
      (∃ ε, Tendsto (fun n => ε n / u n) 𝓕.𝒰 (𝓝 0) ∧ ∀ᶠ n in 𝓕.𝒰, exc (X n) (Y n) ≤ e * u n + (ε : I → ℝ) n) ∧
      (σ < w → 𝓕.Rational (Printed.Sheaves.system W X) ∧ 𝓕.cls (Printed.Sheaves.system W X) + 𝓕.cls G ≤ 𝓕.cls R) by
    obtain ⟨X, x, tx, ⟨ε, zero, near⟩, le⟩ := this
    obtain ⟨s, eq⟩ := Printed.Sheaves.isSubspace u0 kw (x · |>.1) tx
    have ρ := 𝓕.tendsto_lim (f := fun n => exc (X n) (Y n) / u n) (a := 0) (b := w + 1) ((tw.eventually_le_const (lt_add_one w)).mono fun n h =>
      ⟨div_nonneg (exc_nonneg ..) (u0 n).le, (div_le_div_of_nonneg_right (excess_mono₃ (x n).2.2 (lo n)) (u0 n).le).trans h⟩)
    refine ⟨X, _, ⟨s, fun h => (le (by linarith)).1, rfl⟩, (x · |>.2.1), (x · |>.2.2), eq, ⟨_, ?_, ρ⟩, ?_⟩
    · simpa using le_of_tendsto_of_tendsto ρ (zero.const_add e) (near.mono fun n h => by
        dsimp only; rwa [div_le_iff₀ (u0 n), add_mul, div_mul_cancel₀ _ (u0 n).ne'])
    have : (w - σ) • (𝓕.cls (Printed.Sheaves.system W X) + 𝓕.cls G) ≤ (w - σ) • 𝓕.cls R := by
      obtain z | z := σw.eq_or_lt
      exacts [by simp [← z], smul_le_smul_of_nonneg_left (le (by linarith)).2 σw]
    rw [eq, ← sub_nonneg]
    convert sub_nonneg.2 (add_le_add pieces this) using 1
    module
  obtain z | z := σw.eq_or_lt
  · rw [← z] at tr ⊢
    refine ⟨W, fun n => ⟨(𝓕.term n).le (kw n), lo.trans hi n, le_rfl⟩, by simp, ⟨_, tr, ?_⟩, fun h => by linarith⟩
    filter_upwards [tw', ranks] with n ⟨N, A, D, _, _, _, _, _, l, a, b⟩ ⟨p, _⟩
    simp only [eR, ← a, ← b, Sys.rank_sys] at p ⊢
    rw [← sub_le_iff_le_add', le_div_iff₀ p]
    linarith [exc_nonneg (N ⊓ Y n) D]
  obtain ⟨Z, ε, k, le, zero, x⟩ := Sheaf.untwist (C := (w + 1) / (w - σ)) kw lo hi g t.over (r (by linarith)) (by
    filter_upwards [ranks, tw.eventually_lt (tr.const_mul ((w + 1) / (w - σ))) (by simp [z.ne'])] with n ⟨p, _⟩ h
    rw [← mul_div_assoc, div_lt_div_iff_of_pos_right (u0 n), ← mul_div_assoc, lt_div_iff₀' p] at h
    exact h.le) tw'
  have ne (n) : Nonempty {X // 𝓕.field n X ∧ B n ≤ X ∧ X ≤ W n} := ⟨B n, fb n, le_rfl, lo.trans hi n⟩
  obtain ⟨X, x⟩ := (skolem (α := fun n => {X // 𝓕.field n X ∧ B n ≤ X ∧ X ≤ W n}) (P := fun n X => Sheaf.Spanned (𝓕.const n) (𝓕.field n) (Z n) (W n) (B n) (Y n) X.1
    ((R n).rank / (T n * G n).rank) (e * u n) (ε n))).1 (x.mono fun n ⟨X, x⟩ => ⟨⟨X, x.1, x.2.1, x.2.2.1⟩, x⟩)
  replace zero : Tendsto (fun n => ε n * exc (W n) (B n) / u n) 𝓕.𝒰 (𝓝 0) := by simpa [mul_div_assoc] using zero.mul tw
  have tx : Tendsto (fun n => exc (W n) (X n).1 / u n) 𝓕.𝒰 (𝓝 (w - σ)) := tr.congr_dist <| squeeze_zero' (.of_forall fun _ => dist_nonneg)
    (x.mono fun n x => by rw [dist_comm, Real.dist_eq, ← sub_div, abs_div, abs_of_pos (u0 n)]; exact div_le_div_of_nonneg_right x.2.2.2.2.1 (u0 n).le) zero
  obtain ⟨y, l⟩ := Sheaf.cls_below (P := Printed.Sheaves.system W fun n => (X n).1) k ((tx.eventually_const_lt z).mono fun n h =>
    Sys.over_sys.2 ⟨kw n, (X n).2.1, (div_pos_iff_of_pos_right (u0 n)).1 h⟩) (x.mono fun _ x => x.2.2.2.1)
  exact ⟨_, fun n => (X n).2, tx, ⟨_, by simpa [mul_div_assoc (2 : ℝ)] using zero.const_mul 2, x.mono fun _ x => x.2.2.2.2.2⟩,
    fun _ => ⟨y, (add_le_add l le_rfl).trans le⟩⟩

theorem Subsheaf.exists_span (b : 𝓕.Subsheaf B) (lo : B ≤ Y) (g : HasRoots 𝓕 G a) (t : 𝓕.Rational T)
    (v : ∀ᶠ n in 𝓕.𝒰, Sys.Valued (𝓕.const n) e (T n * G n) (K n) ⊤ (B n) (Y n))
    (share : Tendsto (fun n => (K n).rank / (T n * G n).rank) 𝓕.𝒰 (𝓝 σ)) :
    ∃ X, 𝓕.Subsheaf X ∧ B ≤ X ∧ 𝓕.corank X = 𝓕.corank B - σ ∧ 𝓕.corank Y - 𝓕.corank (X ⊔ Y) ≤ e ∧
      𝓕.chern X + σ • 𝓕.cls K ≤ 𝓕.chern B + σ • 𝓕.cls G + 𝓕.cls T := by
  obtain ⟨B', f, le, eq⟩ := Sheaf.exists_field b.field
  obtain ⟨X, η, h, l, -, c, ⟨ρ, small, near⟩, main⟩ := exists_span_in (e := e) (K := K) (σ := σ) ((b.congr eq).1.hasClass f) (le.trans lo) le_top g t
    ((v.and eq).mono fun n h => by simpa [h.2] using h.1) (by simpa only [Pi.one_apply, div_one])
  have same : ∀ᶠ n in 𝓕.𝒰, (X ⊔ B) n = X n := eq.mono fun n h => sup_eq_left.2 (h ▸ l n)
  obtain ⟨x, e⟩ := h.subsheaf.1.congr same
  simp only [Sheaf.corank_eq, corank_of_gap (gap_eq_zero eq), (b.congr eq).2] at c main
  refine ⟨_, x, le_sup_right, (corank_of_gap (gap_eq_zero same)).trans c, ?_, ?_⟩
  · rwa [sup_assoc, sup_eq_right.2 lo, tendsto_nhds_unique (tendsto_excess_corank X Y) (near.congr (by simp))]
  · rw [e, h.subsheaf.2]
    exact main.trans (add_le_add le_rfl (smul_le_of_le_one_left (Nef.cls T).nonneg (corank_le_one B)))

end
end Maass.Varieties
