import Gln.GaussianModel.SteinbergRankThree.Descent.RuledSurface.Heights.Semicontinuous.RuzsaInequality
import Gln.GaussianModel.SteinbergRankThree.Descent.RuledSurface.Boxes.FineLineBundles

namespace SteinbergRankThree.Descent.Base
open GaussianFoundations GaussianFoundations.Galois Maass Hodge Hodge.Variety Filter Topology
variable {G : HaarGroup} {B : Base G} {Φ : B.Flow} {ξ N : B.SurfaceClass} {a u v δ ε : ℝ}

theorem _root_.SteinbergRankThree.Hodge.Family.Rational.vol_le_of_tendsto {Ω : Lin} [Tensor Ω] [Complete Ω] {V : Hodge.Variety Ω} {𝓕 : Family V} {X : ℕ → Sys Ω} {ξ : V.Cl}
    (x : 𝓕.Rational X) (fin : ∀ n, V.Finite (X n)) (t : Tendsto (fun n => (𝓕.unit n)⁻¹ • V.cls (X n)) 𝓕.𝒰 (𝓝 ξ)) : 𝓕.vol X ≤ ξ ⬝ ξ := by
  refine le_of_forall_sub_le fun ε e => ge_of_tendsto (((continuous_id.hodgeDot continuous_id).tendsto _).comp t)
    ((Family.vol_le_cls x (B := ‖ξ‖ + 1) ?_ e).mono fun n h => ?_)
  · filter_upwards [t.norm.eventually_le_const (lt_add_one _)] with n h
    exact ⟨fin n, by rwa [norm_smul_of_nonneg (inv_pos.2 (𝓕.unit_pos n)).le, inv_mul_le_iff₀' (𝓕.unit_pos n)] at h⟩
  · simp only [Function.comp, id, smul_dot, dot_smul]
    linear_combination (le_div_iff₀ (𝓕.sq_unit_pos n)).2 h

theorem Flow.Scales.exists_attains (h : Φ.Scales ξ) (n : Nef ξ) (u0 : 0 < u) (v0 : 0 < v) (lt : v < (u • B.H + ξ) ⬝ (u • B.H + ξ)) (d : 0 < δ) :
    ∃ F Z θ, B.V.Width F (2 * u) ∧ B.V.Finite Z ∧ θ ∈ Set.Ioc (0 : ℝ) 1 ∧ ‖B.V.cls F - u • B.H‖ ≤ 1 ∧ ‖B.V.cls Z - ξ‖ ≤ 1 ∧
      ∀ k : ℕ, 0 < k → ∃ᶠ q in B.V.pads (θ * k), B.V.Attains δ ((F * Z) ^ k) (k ^ 2 * v) q := by
  have := B.near_neBot n
  have := B.V.pads_neBot u0
  have sq : Continuous fun a : B.SurfaceClass => a ⬝ a := by fun_prop
  have lim : Tendsto (fun p => B.V.cls p.1) (B.V.pads u) (𝓝 (u • B.H)) := B.v.tower.tendsto_pads u0
  have width := B.eventually_width (lt_two_mul_self u0)
  have near : Tendsto Prod.fst (B.V.pads u) (B.near (u • B.H)) :=
    tendsto_inf.2 ⟨tendsto_comap_iff.2 lim, tendsto_principal.2 (width.mono fun _ => .of_width)⟩
  obtain ⟨⟨F, _⟩, w, a, lt⟩ := (width.and ((near.eventually (Φ.eventually_cls_fine (fun s => by rw [map_smul, Φ.cl_H, smul_comm]) one_pos)).and
    (((sq.tendsto _).comp (lim.add_const ξ)).eventually_const_lt lt))).exists
  obtain ⟨Z, z, b, le⟩ := ((B.near_finite ξ).and ((Φ.eventually_cls_fine h one_pos).and
    (((sq.tendsto _).comp ((B.tendsto_near ξ).const_add (B.V.cls F))).eventually_const_le lt))).exists
  have f : B.V.Finite F := .of_width w
  rw [Function.comp, ← cls_mul f z] at le
  obtain ⟨θ, full, mem⟩ := ((Φ.eventually_hull_fine (f.mul z) v0.le (mul_pos d v0)).and (Ioc_mem_nhdsGT one_pos)).exists
  obtain ⟨m, full, m0⟩ := ((eventually_forall_ge_atTop.2 full).and (eventually_gt_atTop 0)).exists
  refine ⟨Φ.fine 1 m F, Φ.fine 1 m Z, θ, by simpa using Φ.width_fine w one_pos m0, Φ.finite_fine z 1 m, mem, a m m0, b m m0, fun k k0 => ?_⟩
  have := Φ.finePads_neBot k (mul_pos m0 k0) mem.1
  refine ((full _ (Nat.le_mul_of_pos_right m k0) k (by positivity)).mono fun q h => ?_).frequently.filter_mono (Φ.finePads_le (by positivity) (mul_pos m0 k0))
  rw [min_eq_right le, Flow.fine, pow_mul, Φ.sys_pow ((f.mul z).pow m).over, show (k / (m * k : ℕ) : ℝ) = 1 / m by push_cast; field] at h
  rw [Attains, ← Φ.fine_mul f z, Flow.fine]
  rw [← mul_assoc] at h ⊢
  rw [← div_div _ _ v, le_div_iff₀ v0]
  linarith [neg_le_of_abs_le h]

open Family in
theorem Flow.IsNull.eventually_le_dot (h : Φ.IsNull N) {𝓕 : Family B.V} {X Y : ℕ → Sys B.Ω} {m : ℕ → ℕ} (l : Tendsto (fun n => m n / 𝓕.unit n) 𝓕.𝒰 (𝓝 1))
    (x : 𝓕.Rational X) (y : ∀ᶠ n in 𝓕.𝒰, B.V.Finite (Y n)) (c : 𝓕.Covers Y X) (deg : ∃ᶠ W in B.near N, a ≤ 𝓕.inter (fun n => W ^ m n) X) (e : 0 < ε) :
    ∀ᶠ n in 𝓕.𝒰, (a - ε) * 𝓕.unit n ≤ N ⬝ B.V.cls (Y n) := by
  obtain ⟨ε, rfl⟩ : ∃ γ, 4 * γ = ε := ⟨ε / 4, by ring⟩
  replace e : 0 < ε := by linarith
  obtain low | v0 := le_or_gt (a - ε) 0
  · exact .of_forall fun n => (mul_nonpos_of_nonpos_of_nonneg (by linarith) (𝓕.unit_pos n).le).trans (h.nef.dot_nonneg (nef_cls _))
  have a0 : 0 < a := by linarith
  obtain ⟨r, r1, r0, lt⟩ := ((eventually_gt_nhds one_pos).and
    (((show Continuous fun r : ℝ => r ^ 2 * a by fun_prop).tendsto 1).eventually_const_lt (u := a - ε) (by simpa))).exists_lt
  obtain ⟨u, u0, wide⟩ := exists_pos_lt_mul (sub_pos.2 lt) ((a - ε) * a)
  obtain ⟨δ, d, ruzsa⟩ := IsSharp.exists_ruzsa_vol (V := B.V) (H := B.H) B.v.tower.isSharp (fun _ => B.v.tower.tendsto_pads) r0 r1
  have sq (b : B.SurfaceClass) (t : ℝ) : (b + t • N) ⬝ (b + t • N) = b ⬝ b + 2 * t * (N ⬝ b) := by simp [h.null, dot_comm b N]; ring
  have box (u t : ℝ) : (u • B.H + t • N) ⬝ (u • B.H + t • N) = u ^ 2 + 2 * u * t := by
    simp only [sq, smul_dot, dot_smul, dot_comm N, h.degree, show B.H ⬝ B.H = 1 from B.v.tower.H_dot_H]; ring
  have cont : Continuous fun a : B.SurfaceClass => a ⬝ a := by fun_prop
  have pos := 𝓕.unit_pos
  obtain ⟨t, t0, huge⟩ : ∃ t : ℕ → ℝ, (∀ n, 0 < t n) ∧ ∀ n, (𝓕.unit n ^ 2 + ‖B.V.cls (Y n)‖) ^ 2 = t n :=
    ⟨fun n => (𝓕.unit n ^ 2 + ‖B.V.cls (Y n)‖) ^ 2, fun n => by have := pos n; positivity, fun _ => rfl⟩
  choose F Z θ width z mem nearF nearZ full using fun n => Flow.Scales.exists_attains (Φ := Φ) (v := 2 * (u * 𝓕.unit n) * t n)
    (fun s => by rw [map_smul, h.scales, smul_comm]) (h.nef.smul (t0 n).le) (mul_pos u0 (pos n)) (mul_pos (mul_pos two_pos (mul_pos u0 (pos n))) (t0 n))
    (by rw [box]; linarith [pow_pos (mul_pos u0 (pos n)) 2]) d
  have f : 𝓕.Rational F := .of_width (C := 2 * u) (.of_forall fun n => mul_assoc 2 u _ ▸ width n)
  obtain ⟨T, T0, long⟩ := ((eventually_gt_atTop 0).and ((tendsto_natCast_atTop_atTop.atTop_mul_const (sub_pos.2 wide)).eventually_ge_atTop
    ((a - ε) * (u ^ 2 + 1 + 2 * 𝓕.inter F X + 𝓕.vol X) / 2))).exists
  have lim := (B.tendsto_near N).const_smul (T : ℝ)
  obtain ⟨W, deg, w, thin, small⟩ := (deg.and_eventually ((B.near_finite N).and
    (((((continuous_const (y := N)).hodgeDot continuous_id).tendsto _).comp lim |>.eventually_lt_const (u := ε) (by simpa [h.null])).and
      (((cont.tendsto _).comp (lim.const_add (u • B.H))).eventually_lt_const (lt_add_one _))))).exists
  simp only [Function.comp, id, box] at thin small
  have p := Power.rational_pow w l
  have zero {b : ℕ → B.SurfaceClass} {C} (le : ∀ n, ‖b n‖ ≤ C) : Tendsto (fun n => (𝓕.unit n)⁻¹ • b n) 𝓕.𝒰 (𝓝 0) :=
    𝓕.large.inv_tendsto_atTop.zero_smul_isBoundedUnder_le (isBoundedUnder_of ⟨C, le⟩)
  have limW : Tendsto (fun n => (𝓕.unit n)⁻¹ • B.V.cls (((fun n => W ^ m n) ^ T) n)) 𝓕.𝒰 (𝓝 ((T : ℝ) • B.V.cls W)) := by
    convert l.smul_const ((T : ℝ) • B.V.cls W) using 2
    · rw [Pi.pow_apply, cls_pow (w.pow _), cls_pow w]; module
    · rw [one_smul]
  have fin (n) : B.V.Finite (((fun n => W ^ m n) ^ T) n) := (w.pow _).pow T
  replace deg := (mul_le_mul_of_nonneg_left deg T.cast_nonneg).trans_eq (inter_pow_left p x T).symm
  replace p := p.pow T
  generalize (fun n => W ^ m n) ^ T = P, (T : ℝ) • B.V.cls W = ζ at *
  have hi : 𝓕.vol (F * P) ≤ (u • B.H + ζ) ⬝ (u • B.H + ζ) := (f.mul p).vol_le_of_tendsto (fun n => .mul (.of_width (width n)) (fin n)) (by
    convert ((zero nearF).const_add (u • B.H)).add limW using 2 with n
    · rw [Pi.mul_apply, cls_mul (.of_width (width n)) (fin n)]; have := pos n; match_scalars <;> field
    · rw [add_zero])
  have i0 := (mul_pos (Nat.cast_pos.2 T0) a0).trans_le deg
  have lo : 2 * 𝓕.inter P X ≤ 𝓕.vol (P * X) := by linarith [vol_mul p x, vol_nonneg p, vol_nonneg x]
  have big : 0 < 𝓕.vol (P * X) := by linarith
  have ratio : a - ε ≤ r ^ 2 * u * 𝓕.vol (P * X) / 𝓕.vol (P * X * F) := by
    have : 0 < r ^ 2 * u - (a - ε) := pos_of_mul_pos_left (b := a) (by linarith [mul_pos u0 v0]) a0.le
    grw [le_div_iff₀ (big.trans_le ((covers_mul (p.mul x).over f.over).vol_le ((p.mul x).mul f) (p.mul x).over)), ← mul_rotate F, vol_mul (f.mul p) x,
      mul_inter f p x, hi, small, ← lo]
    linear_combination 2 * long + 2 * (r ^ 2 * u - (a - ε)) * deg
  obtain ⟨η, key, -, η1⟩ := ((ruzsa (Y := P * Y) (p.mul x) (y.mono fun n => (fin n).mul) f big (c.mul_left p.over)).and (Ioc_mem_nhdsGT e)).exists
  have limD := (((zero (b := fun n => θ n • B.H) fun n => by grw [norm_smul_of_nonneg (mem n).1.le, (mem n).2]).add (zero nearZ)).add limW).const_add (η • B.H)
  filter_upwards [key, y, limD.norm.eventually_le_const (lt_add_one _), 𝓕.large.eventually_ge_atTop (‖η • B.H + (0 + 0 + ζ)‖ + 1),
    (𝓕.large.const_mul_atTop e).eventually_ge_atTop 1, ((((continuous_const (y := N)).hodgeDot continuous_id).tendsto _).comp limD).eventually_le_const
      (u := 2 * ε) (by simp only [id, zero_add, dot_add, dot_smul, dot_comm N B.H, h.degree]; linarith)] with n key y norm large one thin
  have pos := pos n; have t0 := t0 n
  replace key := key (z n) (mem n).1 (by positivity) (full n)
  dsimp only [Function.comp, id] at thin
  replace norm := norm.trans large
  generalize eq : η • B.H + (_ + _) = D at norm thin
  rw [show (θ n + η * 𝓕.unit n) • B.H + B.V.cls ((P * Y) n) + B.V.cls (Z n) = 𝓕.unit n • D + B.V.cls (Y n) + t n • N by
    rw [← eq, Pi.mul_apply, cls_mul (fin n) y]; match_scalars <;> field, sq, dot_add N, dot_smul _ N] at key
  have le : (𝓕.unit n • D + B.V.cls (Y n)) ⬝ (𝓕.unit n • D + B.V.cls (Y n)) ≤ t n := by
    grw [le_of_abs_le (abs_dot_le ..), ← huge, ← pow_two, norm_add_le, norm_smul_of_nonneg pos.le, norm, ← pow_two]
  exact le_of_mul_le_mul_left (by linear_combination (key + le) / 2 + t n * 𝓕.unit n * (ratio + thin) + t n * one + t0.le / 2) t0

theorem Flow.IsNull.exists_dot_le (h : Φ.IsNull N) {X : Sys B.Ω} (x : B.V.Finite X) (e : 0 < ε) :
    ∃ δ > 0, ∀ Y, B.V.Finite Y → Sys.Covers B.V.const δ Y X → N ⬝ B.V.cls X ≤ N ⬝ B.V.cls Y + ε := by
  by_contra! bad
  choose Y y c lt using fun n : ℕ => bad (1 / (n + 1) / (n + 1)) (by positivity)
  obtain ⟨n, le⟩ := (h.eventually_le_dot (𝓕 := B.V.powers) (Y := fun n => Y n ^ (n + 1)) (m := (· + 1)) (a := N ⬝ B.V.cls X - ε / 2)
    (Power.tendsto_self (by simp)) (Fixed.rational_up x) (.of_forall fun n => (y n).pow _)
    (fun δ d => ((tendsto_one_div_add_atTop_nhds_zero_nat.eventually_le_const d).filter_mono B.V.powers.le_atTop).mono fun n l =>
      ((c n).pow (y n).over x.over _).mono (by rwa [Nat.cast_succ, mul_div_cancel₀ _ (by positivity)]))
    (have := B.near_neBot h.nef; Eventually.frequently (by
      filter_upwards [B.near_finite N, (((continuous_id.hodgeDot (continuous_const (y := B.V.cls X))).tendsto _).comp (B.tendsto_near N)).eventually_const_le
        (sub_lt_self _ (half_pos e))] with W w l
      exact l.trans (inter_up w x).ge)) (half_pos e)).exists
  rw [cls_pow (y n), dot_smul, powers_unit, Nat.cast_succ] at le
  linarith [mul_lt_mul_of_pos_left (lt n) (n.cast_add_one_pos (α := ℝ))]

end SteinbergRankThree.Descent.Base
