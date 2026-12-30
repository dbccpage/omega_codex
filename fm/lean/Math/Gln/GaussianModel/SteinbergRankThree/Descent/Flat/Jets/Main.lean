import Gln.GaussianModel.SteinbergRankThree.Descent.Flat.Jets.Layers
import Gln.GaussianModel.SteinbergRankThree.Descent.Flat.Jets.Relations
import Gln.GaussianModel.SteinbergRankThree.Descent.Flat.Jets.Translates

namespace SteinbergRankThree
open GaussianFoundations GaussianFoundations.Galois Maass Hodge Hodge.Family Hodge.Variety Filter Topology

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {X : ℕ → Sys Ω}

theorem Hodge.Family.proj_le_of_tendsto {V : Hodge.Variety Ω} {𝓕 : Family V} {a : V.Cl} (x : 𝓕.Rational X) (f : ∀ n, V.Finite (X n))
    (t : Tendsto (fun n => (𝓕.unit n)⁻¹ • V.cls (X n)) 𝓕.𝒰 (𝓝 a)) : 𝓕.proj X ≤ a := by
  have key {Y} (y : V.Finite Y) : 2 * (V.cls Y ⬝ (𝓕.proj X - a)) ≤ a ⬝ a + 1 := by
    have l := 𝓕.rational_line y
    have t : Tendsto (fun n => (𝓕.unit n)⁻¹ • V.cls ((𝓕.line Y * X) n)) 𝓕.𝒰 (𝓝 (V.cls Y + a)) := by
      simpa [line, cls_mul (y.pow _) (f _), cls_pow y, smul_smul, div_eq_inv_mul] using ((tendsto_nat_ceil_div_atTop.comp 𝓕.large).smul_const (V.cls Y)).add t
    have u : 𝓕.vol (𝓕.line Y * X) - 1 ≤ (V.cls Y + a) ⬝ (V.cls Y + a) := ge_of_tendsto (((continuous_id.hodgeDot continuous_id).tendsto _).comp t) <|
      (vol_le_cls (B := ‖V.cls Y + a‖ + 1) (l.mul x) ((t.norm.eventually_le_const (lt_add_one _)).mono fun n h => ⟨(y.pow _).mul (f n), by
        rwa [norm_smul, norm_inv, Real.norm_of_nonneg (𝓕.unit_pos n).le, inv_mul_le_iff₀' (𝓕.unit_pos n)] at h⟩) one_pos).mono fun n h => by
        rw [← le_div_iff₀ (𝓕.sq_unit_pos n)] at h; exact h.trans_eq (by simp; ring)
    have v := vol_add_inter_le l x
    rw [(𝓕.pure_line y).2, ← cls_dot_proj x y] at v
    simp only [add_dot, dot_add, dot_sub, dot_comm a (V.cls Y)] at u ⊢; linarith
  intro Y
  by_cases y : V.Finite Y
  swap; · simp [cls_of_not y]
  by_contra! l
  obtain ⟨j, h⟩ := exists_lt_nsmul (sub_pos.2 l) ((a ⬝ a + 1) / 2)
  have k := key (y.pow j)
  rw [cls_pow y, smul_dot, dot_comm, sub_dot] at k
  rw [nsmul_eq_mul] at h; linarith

variable {G : HaarGroup}

namespace Surface.Var

variable [IsRich Ω] {P : Type} [MulAction G P] {S : Surface Ω G P} {v : S.Var} [v.Pointed] {𝓕 : Family v.variety} {w : ℝ}

theorem exists_thin_pads {T : ℕ → Frame Ω G P} (m : ∀ n, T n ∈ v.frames) (e : ∀ n, (T n).width = 𝓕.unit n * w) {Q : ℕ → Profile G → Prop}
    (q : ∀ n, ∀ᶠ γ in thin G, Q n γ) : ∃ γ : ℕ → Profile G, (∀ n, Q n (γ n)) ∧
      (𝓕.Rational fun n => v.pad (T n) (γ n)) ∧ (𝓕.proj fun n => v.pad (T n) (γ n)) ≤ w • v.H := by
  choose γ q f near using fun n => (Eventually.and (Level.thin_bot.le (q n)) ((v.tower.thin_fits (m n)).and
    (Metric.tendsto_nhds.1 ((v.tower.tendsto_pad (m n)).const_smul (𝓕.unit n)⁻¹) _ (inv_pos.2 (𝓕.unit_pos n))))).exists
  have r : 𝓕.Rational fun n => v.pad (T n) (γ n) := .of_width (C := 3 * w) (.of_forall fun n =>
    (v.width_pad' (m n) (f n).fits (f n).ne_zero (f n).fixes).mono (by rw [e]; linarith))
  refine ⟨γ, q, r, proj_le_of_tendsto r (fun n => (f n).finite) (tendsto_iff_dist_tendsto_zero.2 ?_)⟩
  exact squeeze_zero (fun _ => dist_nonneg) (fun n => by simpa [e, smul_smul, (𝓕.unit_pos n).ne'] using (near n).le) 𝓕.large.inv_tendsto_atTop

end Surface.Var

namespace Descent.Base
open Surface.Var

variable {A : Base G} {F : A.Over} {𝓕 : Family F.V} {D : F.SurfaceClass}

theorem Twist.fits_term (t : Twist F 𝓕) {T ψ} (m : T ∈ A.v.frames) (f : A.S.Fits T ψ) (n) : F.S.Fits (F.ground.frame (t.frame n T)) (𝓕.unit n • ψ) :=
  ⟨F.v.subset (F.ground.mem (t.mem n m)), F.nhd_eq ▸ (Divisor.tsupport_smul_subset ..).trans f.small, by
    simpa [F.bound_eq, F.ground.width_eq (t.mem n m), t.width_eq n m, (𝓕.unit_pos n).le, 𝓕.unit_pos n, mul_left_comm A.S.bound] using f.wide⟩

theorem Twist.exists_jets (t : Twist F 𝓕) {c : ℝ} (plus : Nef (c • F.H + D)) (minus : Nef (c • F.H - D)) {T} (m : T ∈ A.v.frames)
    {N B : ℕ → F.Ω.Sub Unit} {C : ℝ} (b : ∀ n, F.v.const (N n) ∧ F.v.field (B n)) (o : ∀ n, On T.sitesᶜ (N n) ∧ On T.sitesᶜ (B n))
    (r : 𝓕.Rational fun n => sys (N n) (B n))
    (_bounded : ∀ Λ ≥ 0, 𝓕.hullAt (fun n => sys (N n) (B n)) T.width Λ ≤ 𝓕.hullAt (fun n => sys (N n) (B n)) T.width C) (_pos : 0 < C)
    (narrow : c * T.width < |(𝓕.proj fun n => sys (N n) (B n)) ⬝ D|) :
    ∃ ψ ≠ 0, A.S.Fits T ψ ∧ letI L n := F.ground.frame (t.frame n T); letI Y n := F.v.jets (L n) (𝓕.unit n • ψ) (B n)
      (𝓕.Rational fun n => sys (N n ⊓ (L n).space) (Y n)) ∧ (𝓕.proj fun n => sys (N n ⊓ (L n).space) (Y n)) ⬝ D ≠ 0 ∧
      ∀ (Q Z : ℕ → F.Ω.Sub Unit) (φ : ℕ → F.Ω.Map Unit Unit) (c : ℝ), (∀ᶠ n in 𝓕.𝒰, F.v.const (Q n) ∧ F.v.const (φ n).graph ∧ F.v.field (Z n) ∧
        Indep (Z n) (Q n) ∧ (φ n).image (Q n) ≤ N n ⊓ (L n).space ∧ Z n ⊓ Q n = (φ n).preimage (Y n) ⊓ Q n ∧ exc (N n) (B n) ≤ c * rk (Q n)) →
          t.terms.range (ulim 𝓕.𝒰 Z) := by
  obtain ⟨ε, e, small⟩ := exists_pos_mul_lt (sub_pos.2 narrow) (3 * c + 1)
  obtain ⟨_, near, shift⟩ := exists_dot_shift r plus minus e
  obtain ⟨U, near, sub, compact⟩ := local_compact_nhds near
  obtain ⟨T', m', rfl⟩ := A.v.exists_frame e
  obtain ⟨ψ, ⟨x, degree⟩, z, f, f', supp, range⟩ := ((t.thin_degree_jets m b o r (lt_add_of_pos_right _ e)).and_eventually <| thin_ne_zero.and <|
    (A.S.thin_fits (A.v.subset m)).and <| (A.S.thin_fits (A.v.subset m')).and <|
      (thin_support (interior_mem_nhds.2 near)).and (t.thin_range_jets m b o r)).exists
  have mem {T} (m : T ∈ A.v.frames) (n) := F.ground.mem (t.mem n m)
  have off (n) : letI R := (F.ground.frame (t.frame n T)).sitesᶜ; On R (N n) ∧ On R (B n) := by
    simpa only [F.ground.sites_eq (t.mem n m), t.sites_eq n m] using o n
  have area (n) : 0 < (𝓕.unit n • ψ).area := by have := Divisor.area_pos.2 z; have := 𝓕.unit_pos n; rw [Divisor.area_smul]; positivity
  refine ⟨ψ, z, f, x, fun zero => ?_, range⟩
  obtain ⟨γ, layers, y, pad⟩ := exists_thin_pads (𝓕 := 𝓕) (w := T'.width) (mem m') (fun n => by simp [F.ground.width_eq (t.mem n m'), t.width_eq n m'])
    fun n => eventually_imp_distrib_left.2 fun p => thin_layers (mem m n) (mem m' n) (t.fits_term m f n) (t.fits_term m' f' n) (Divisor.area_pos.1 (area n))
      (subset_interior_iff_mem_nhdsSet.1 ((Divisor.tsupport_smul_subset ..).trans supp)) (b n).1 (off n).1 ⟨(b n).2, (off n).2⟩ p (inv_pos.2 (𝓕.unit_pos n))
  have lower {s : ℝ} (a : |s| = 1) (nef : Nef (c • F.H + s • D)) :=
    le_dot_proj_of_mix (s := fun n => (fun u => sys (N n) (F.v.act u (B n))) '' U) (r := (c • F.H + s • D) ⬝ 𝓕.proj (fun n => sys (N n) (B n)) - T'.width)
      (d := F.H ⬝ 𝓕.proj fun n => sys (N n) (B n)) (y.mul x) nef (fun δ d => by
        filter_upwards [r.over, 𝓕.large.inv_tendsto_atTop.eventually_le_const d] with n h l
        obtain ⟨ι, _, p, u, i, s, k⟩ := layers n (Sys.over_sys.1 h).2.2
        exact ⟨ι, _, p, _, fun a => ⟨(i a).1, _, (i a).2, rfl⟩, s, fun M o Λ q => (k M o Λ q).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right l q))⟩)
      (fun _ => ⟨_, _, mem_of_mem_nhds near, rfl⟩) fun X h => by
        choose u k e using h
        obtain rfl : F.v.shift u (fun n => sys (N n) (B n)) = X := funext fun n =>
          (Sys.map_sys _ (F.V.le (b n).1) (b n).2).trans ((congrArg (sys · _) (F.v.act_const _ (b n).1)).trans (e n))
        refine ⟨rational_shift r compact k, (degree_shift r compact k).le, ?_⟩
        have l := shift u fun n => sub (k n)
        rw [← one_mul |_|, ← a, ← abs_mul] at l
        simp only [add_dot, smul_dot, degree_shift r compact k]; linarith only [neg_le_of_abs_le l]
  have p := lower abs_one (by simpa); have q := lower (s := -1) (by simp) (by simpa [← sub_eq_add_neg])
  have p' := plus.dot_le pad; have q' := minus.dot_le pad
  have u := plus.dot_nonneg F.v.tower.nef_H; have v := minus.dot_nonneg F.v.tower.nef_H
  rw [dot_comm] at zero small
  simp only [proj_mul y x, add_dot, sub_dot, smul_dot, dot_add, dot_smul, zero, show F.H ⬝ F.H = 1 by simp] at p q p' q' u v
  have degree := mul_le_mul_of_nonneg_left degree (show 0 ≤ c by linarith only [u, v])
  refine (lt_sub_iff_add_lt.1 small).not_ge (abs_le.2 ⟨?_, ?_⟩)
  · linarith only [q, q', degree, mul_nonneg e.le u]
  · linarith only [p, p', degree, mul_nonneg e.le v]

end Descent.Base
end SteinbergRankThree
