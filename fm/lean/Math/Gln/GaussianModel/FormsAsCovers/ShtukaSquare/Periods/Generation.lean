import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Periods.Nakayama

noncomputable section
namespace FormsAsCovers.Blur.Periods
open Grand Grand.Toric QuaternionForms Submodule Filter Topology Total
open scoped ENNReal

variable {E κ 𝔾 R : Type} [AddCommGroup E] [Module ℚ E] {S : Set (Val E)} {𝔅 : Point S} {d : ℕ} [Ring R] {X : Total R S d} {σ : R} {W D D' k : Val E → ℝ} {η : ℝ} {w t μ : ℚ}

variable (X 𝔅) in
theorem Total.eventually_shift (p : IsPolytope D) (C : ℕ) (pos : 0 < η) :
    ∀ᶠ M : ℚ in atTop, X.G (X.Γ (D + (M : ℝ) • 𝔅.A)) (X.Γ (D + lin (C • (𝔅.ϖ + 𝔅.ϖ')) + (M : ℝ) • 𝔅.A)) ≤ .ofReal (M ^ 2 * η) := by
  obtain ⟨a, b, c, e⟩ : ∃ a b c : ℝ, ∀ M ≥ (0 : ℚ), X.G (X.Γ (D + (M : ℝ) • 𝔅.A)) ⊥ = .ofReal (a + M * b + M ^ 2 * c) := ⟨_, _, _, fun _ => X.vol_add p 𝔅.isPolytope_A 𝔅.of_A_cube⟩
  filter_upwards [eventually_ge_atTop 1, ((tendsto_ratCast_atTop_iff.2 tendsto_id).atTop_mul_const pos).eventually_ge_atTop (|2 * C * b + 4 * C ^ 2 * c| + 4 * C * c)] with M one big
  have z := zero_le_one.trans one
  have z' : 0 ≤ M + 2 * C := by positivity
  have pA := 𝔅.isPolytope_A.ratCast_smul z
  have q := p.add (𝔅.isPolytope_A.ratCast_smul z')
  have r := (p.add (isPolytope_lin (C • (𝔅.ϖ + 𝔅.ϖ')))).add pA
  have mul {x y : ℝ} (l : x ≤ y) := mul_le_mul_of_nonneg_left l C.cast_nonneg
  have := X.G.add_of_le (X.Γ_le r q fun G => by
    have : G (C • (𝔅.ϖ + 𝔅.ϖ')) = C * (G 𝔅.ϖ + G 𝔅.ϖ') := by rw [map_nsmul, map_add, nsmul_eq_mul]
    poles [this, mul (𝔅.le_B G), mul (𝔅.B_le_A G)]) bot_le
  rw [e _ z', X.vol r, add_right_comm D, Chow.of_add (p.add pA).toric (isToric_lin _), show Chow.of (lin _) = 0 from Chow.of_unit _, add_zero, ← X.vol (p.add pA), e M z] at this
  refine (X.G.mono_left (X.Γ_le (p.add pA) q fun G => by poles [mul (𝔅.A_nonneg G)])).trans ?_
  rw [add_right_comm D]
  refine (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).1 (this.trans_le (le_trans (ENNReal.ofReal_le_ofReal ?_) ENNReal.ofReal_add_le))
  have one : (1 : ℝ) ≤ M := mod_cast one
  rw [id] at big; push_cast
  nlinarith only [one, big, le_abs_self (2 * C * b + 4 * C ^ 2 * c), abs_nonneg (2 * C * b + 4 * C ^ 2 * c)]

variable [Group 𝔾] [MulAction 𝔾 𝔅.C]

variable (κ 𝔾 𝔅 d) in
structure Models where
  lam : 𝔅.C → ℝ
  h : 𝔅.C → ℝ
  nonneg (c) : 0 ≤ h c
  θ : E
  eq (c) : 𝔅 c θ = lam c - h c
  chart : 𝔅.C → κ
  twist : 𝔾 → Set E
  grid (L : ℝ) : ∃ k C s : ℕ, 0 < s ∧ ∀ v, ∃ (ι : Type) (_ : Fintype ι) (_ : Nonempty ι), L * (k + 1) ^ (d - 1) ≤ Fintype.card ι ∧
    ∀ N, s ∣ N → ∀ δ > (0 : ℝ), ∃ (g : ι → 𝔾) (τ : ι → E) (z : E) (ε : _), (∀ i, τ i ∈ twist (g i)) ∧ Grid κ 𝔅 d lam ε k N (fun i c => lam (g i • c) + 𝔅 c (τ i)) z ∧
      (∀ c, ε c ≤ δ * h c + C * 𝔅.e c) ∧ (∀ i c, ε c ≤ δ * h (g i • c) + C * 𝔅.e (g i • c)) ∧ ∀ i c, chart (g i • c) = v → lam (g i • c) + 𝔅 c (τ i) ≤ 𝔅 c z + ε c

namespace Models
variable (P : Models κ 𝔾 𝔅 d)

theorem exists_unit (a C : ℚ) : ∃ φ, ∀ c, 𝔅 c φ = a * P.lam c - (a * P.h c + C * 𝔅.e c) :=
  ⟨a • P.θ + C • (𝔅.ϖ + 𝔅.ϖ'), fun c => by simp only [map_add, Val.map_rat, P.eq, Point.e]; ring⟩

variable [Nonempty κ]

variable (X) in
theorem exists_deg_le : ∃ v ≥ 0, ∀ D (C : ℚ), IsFlat d D → (∀ c, D (𝔅 c) ≤ P.lam c + P.h c + C * 𝔅.e c) → X.deg 𝔅 D ≤ v := by
  obtain ⟨k, C, s, -, h⟩ := P.grid 0
  obtain ⟨ι, _, _, -, h⟩ := h (Classical.arbitrary _)
  obtain ⟨g, τ, z, ε, -, h, l, -⟩ := h 0 (dvd_zero _) _ one_half_pos
  obtain ⟨K, flat, -, near⟩ := h.frame
  refine ⟨(4 : ℚ) ^ d * X.deg 𝔅 K, mul_nonneg (by positivity) (X.deg_nonneg 𝔅 flat.1), fun D C' f le => ?_⟩
  obtain ⟨φ, e⟩ := P.exists_unit (-3) (-(C' + 4 * C))
  rw [← X.deg_affine 𝔅 flat.1 4 φ]
  exact deg_mono f (flat.affine (by norm_num) φ) fun c => by poles [le c, e c, l c, abs_le.1 (near c)]

variable (X) in
theorem exists_diff_le : ∃ v ≥ (0 : ℝ), ∀ {Q δ C : ℚ} {u} (F : Frame 𝔅 d P.lam Q δ u), 1 ≤ Q → δ ≤ 1 → (∀ c, u c = δ * P.h c + C * 𝔅.e c) → ∀ t j t' j' : ℚ,
    0 ≤ t' + j' * δ → t' + j' * δ ≤ t + j * δ → X.deg 𝔅 (F.poly t j) - X.deg 𝔅 (F.poly t' j') ≤ ((t + j * δ) ^ d - (t' + j' * δ) ^ d : ℚ) * v := by
  refine (P.exists_deg_le X).imp fun v => .imp_right fun bound Q δ C u F hQ hδ eu t j t' j' p l => ?_
  have := bound F.P C F.flat fun c => by poles [scale le_rfl (F.near c) 1, eu c, mul_le_mul_of_nonneg_right (Rat.cast_le.2 hδ) (P.nonneg c)]
  rw [Frame.poly, Frame.poly, X.deg_affine 𝔅 F.flat.1, X.deg_affine 𝔅 F.flat.1, ← sub_mul, ← Rat.cast_pow, ← Rat.cast_pow, ← Rat.cast_sub]
  exact mul_le_mul_of_nonneg_left this (Rat.cast_nonneg.2 (sub_nonneg.2 (by gcongr)))

theorem count {ρ δ : ℚ} {k : ℕ} {v x N : ℝ} (pρ : 0 ≤ ρ) (pδ : 0 ≤ δ) (δt : 3 * δ ≤ t) (δw : 4 * δ ≤ w) (pv : 0 ≤ v) (pη : 0 < η)
    (l : x ≤ ((w + t + ρ * k + 2 * δ) ^ d - (t + ρ * k + -2 * δ) ^ d : ℚ) * v)
    (card : ρ ^ 2 * (2 * w * d * (t + ρ + 2 * w) ^ (d - 1) * v + 1) / η * (k + 1) ^ (d - 1) ≤ N) : ρ ^ 2 * (x + 1) ≤ N * η := by
  have : (w + t + ρ * k + 2 * δ) ^ d - (t + ρ * k + -2 * δ) ^ d ≤ 2 * w * d * ((t + ρ + 2 * w) * (k + 1)) ^ (d - 1) := by
    refine (le_abs_self _).trans ((abs_pow_sub_pow_le ..).trans ?_)
    have : 0 ≤ w := by linarith
    have : 0 ≤ (t + 2 * w) * k := mul_nonneg (by linarith) k.cast_nonneg
    have : 0 ≤ ρ * k := by positivity
    gcongr
    exacts [abs_le.2 ⟨by linarith, by linarith⟩, max_le (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ⟨by linarith, by linarith⟩)]
  have one : (1 : ℝ) ≤ (k + 1) ^ (d - 1) := one_le_pow₀ (by simp)
  grw [← card, mul_right_comm (_ / _), div_mul_cancel₀ _ pη.ne', mul_assoc (_ ^ 2)]
  gcongr _ * ?_
  rw [mul_pow] at this
  poles [l, one, mul_le_mul_of_nonneg_right (Rat.cast_le.2 this) pv]

variable [Fintype κ] [DistribMulAction 𝔾 E] [MulSemiringAction 𝔾 R] (sym : X.Symmetric 𝔾) (fix : 𝔅.Fixed 𝔾)
include sym fix

set_option maxHeartbeats 400000 in
theorem exists_small (pw : 0 < w) (pt : 0 < t) (big : Fintype.card κ * w ≤ w + t) (pη : 0 < η) : ∀ᶠ δ : ℚ in 𝓝[>] 0, ∃ (C : ℚ) (D k : Val E → ℝ), IsPolytope k ∧
    (∀ c, D (𝔅 c) ≤ t * P.lam c - δ * P.h c) ∧ (∀ c, (w + t) * P.lam c ≤ k (𝔅 c)) ∧ ∀ σ W, IsUnit σ → X.IsSection σ W →
      (∀ c, W (𝔅 c) ≤ w * P.lam c - (δ * P.h c + C * 𝔅.e c)) → ∃ (g : κ → 𝔾) (τ : κ → E), (∀ v, τ v ∈ P.twist (g v)) ∧
        (∀ v c, P.lam c ≤ P.lam (g v • c) + 𝔅 c (τ v)) ∧ ∃ M > (0 : ℚ),
          X.G (X.V 𝔅 k) ((⨆ v, (X.V 𝔅 D).map (X.act (g v • (σ * X.x (-(w • τ v)))))) ⊔ X.V 𝔅 (k + (M : ℝ) • 𝔅.B)) ≤
            .ofReal (M ^ 2 * ((2 + 3 * Fintype.card κ) * η)) := by
  obtain ⟨v₀, pv, diff⟩ := P.exists_diff_le X
  have small (f : ℚ → ℚ) (c : Continuous f) (l : f 0 * v₀ < η) : ∀ᶠ δ in 𝓝[>] 0, f δ * v₀ < η :=
    ((((Rat.continuous_coe_real.comp c).mul_const v₀).tendsto 0).mono_left nhdsWithin_le_nhds).eventually_lt_const l
  obtain ⟨e, ⟨pe, ew⟩, narrow⟩ := (Eventually.and (Ioo_mem_nhdsGT pw) (small (fun e => (e + t) ^ d - t ^ d) (by fun_prop) (by simpa))).exists
  obtain ⟨b, pb, eb⟩ : ∃ b > 0, e = Fintype.card κ * b := ⟨e / Fintype.card κ, by positivity, by field_simp⟩
  obtain ⟨ρ, eρ⟩ : ∃ ρ, ρ = 2 * t + b := ⟨_, rfl⟩
  have pρ : 0 < ρ := eρ ▸ by positivity
  obtain ⟨k, C, s, ps, grid⟩ := P.grid (ρ ^ 2 * (2 * w * d * (t + ρ + 2 * w) ^ (d - 1) * v₀ + 1) / (b ^ 2 * η))
  choose ι _ _ card grid using grid
  obtain ⟨o⟩ := id ‹Nonempty κ›
  have pK : 0 ≤ ρ * k := by positivity
  filter_upwards [Ioc_mem_nhdsGT (show 0 < min (t / 3) (min (w / 4) 1) by positivity),
    small (fun δ => (e + t + 3 * δ) ^ d - (t + -3 * δ) ^ d) (by fun_prop) (by simpa using narrow),
    small (fun δ => (w + t + 6 * δ) ^ d - (w + t + -3 * δ) ^ d) (by fun_prop) (by simpa)] with δ ⟨pδ, l⟩ one two
  rw [le_min_iff, le_min_iff, le_div_iff₀' three_pos, le_div_iff₀' four_pos] at l
  obtain ⟨Q, eQ⟩ : ∃ Q, Q = w + t + ρ * k + ρ + 16 := ⟨_, rfl⟩
  have all := facts[l, pδ, pe, pρ, pK, eQ]
  have pQ : 0 < Q := by linarith only [all]
  obtain ⟨u, eu⟩ : ∃ u : 𝔅.C → ℝ, ∀ c, u c = δ * P.h c + (Q * C : ℚ) * 𝔅.e c := ⟨_, fun _ => rfl⟩
  have le {x c} (l : x ≤ δ / Q * P.h c + C * 𝔅.e c) : Q * x ≤ u c := (mul_le_mul_of_nonneg_left l (by positivity)).trans_eq (by rw [eu]; push_cast; field_simp)
  choose g τ z ε twist grid hε hε' chart using fun v N => grid v (s * N) (dvd_mul_right ..) (δ / Q) (by positivity)
  obtain ⟨F⟩ : Nonempty (Frame 𝔅 d P.lam Q δ u) :=
    let ⟨υ, e⟩ := P.exists_unit δ (Q * C); let ⟨D, f, _, near⟩ := (grid o 0).frame; ⟨υ, fun c => eu c ▸ e c, D, f, fun c => le ((near c).trans (hε o 0 c))⟩
  have pu (c) : 0 ≤ δ * P.h c ∧ δ * P.h c ≤ u c := ⟨mul_nonneg (by positivity) (P.nonneg c), eu c ▸ le_add_of_nonneg_right (mul_nonneg (by positivity) (𝔅.e_nonneg c))⟩
  have diff := diff F (by linarith only [all]) l.2.2 eu
  have out := F.isFlat (w + t) 6 (by positivity)
  refine ⟨Q * C, F.poly t (-3), F.poly (w + t) 6, out.1, fun c => ?_, fun c => ?_, fun σ W unit hσ hW => ?_⟩
  · poles [F.bounds t (-3) c (by linarith only [all]) (by linarith only [all]), pu c]
  · poles [F.bounds (w + t) 6 c (by linarith only [all]) (by linarith only [all]), pu c]
  simp only [← eu] at hW
  have deep {a : ℚ} (p : 0 < a) : Tendsto (fun N : ℕ => a * (s * N : ℕ)) atTop atTop := (tendsto_natCast_atTop_atTop.comp (tendsto_id.const_mul_atTop' ps)).const_mul_atTop p
  obtain ⟨N, pN, long, long', long''⟩ := ((eventually_gt_atTop 0).and <| ((deep pρ).eventually
    (hσ.eventually_long (𝔅 := 𝔅) unit (F.isFlat (t + ρ * k) (-2) (by linarith only [all])) (F.isFlat (w + t + ρ * k) 2 (by positivity)).1 one_pos)).and <| (deep pb).eventually <|
      (X.isSection_one.eventually_long (𝔅 := 𝔅) isUnit_one (F.isFlat t (-3) (by linarith only [all])) (F.isFlat t 16 (by positivity)).1 pη).and
        (X.isSection_one.eventually_long (𝔅 := 𝔅) isUnit_one (F.isFlat (w + t) (-3) (by linarith only [all])) out.1 pη)).exists
  have pM : 0 < b * (s * N : ℕ) := by positivity
  choose i zoom using fun v => (grid v N).exists_monomial sym fix F hσ hW (fun c => le (hε v N c)) (fun i c => le (hε' v N i c)) eρ rfl eb pδ.le ew.le pb.le l.1
    (by linarith only [all]) pη.le long long' <| by
      rw [← sub_add]; exact count pρ.le pδ.le l.1 l.2.1 pv (by positivity) (diff _ _ _ _ (by linarith only [all]) (by linarith only [all])) (card v)
  refine ⟨fun v => g v N (i v), fun v => τ v N (i v), fun v => twist .., fun v c => ((grid v N).inside _ c).1, _, pM, ?_⟩
  refine (F.coker_le (ζ := fun v => g v N (i v) • (z v N - τ v N (i v))) (fun c => ?_) pe.le ew.le pδ.le l.1 big (by linarith only [all]) pM.le long'').trans ?_
  · rw [abs_eq_max_neg, mul_max_of_nonneg _ _ (Rat.cast_nonneg.2 pQ.le), max_le_iff]
    constructor
    · obtain ⟨v, e⟩ := exists_hull (fun v => g v N (i v) • (z v N - τ v N (i v))) (𝔅 c)
      obtain ⟨c, rfl⟩ := MulAction.surjective (g v N (i v)) c
      obtain ⟨D, -, l, near⟩ := (grid v N).frames (i v)
      exact le (le_trans (by rw [← e, fix.val, map_sub]; poles [l (𝔅 c), abs_le.1 (near c)]) (hε' v N (i v) c))
    · obtain ⟨v, e⟩ : ∃ v, P.chart c = v := ⟨_, rfl⟩
      obtain ⟨c, rfl⟩ := MulAction.surjective (g v N (i v)) c
      have := le_hull (fun v => g v N (i v) • (z v N - τ v N (i v))) v (𝔅 (g v N (i v) • c))
      rw [fix.val, map_sub] at this
      exact le (le_trans (by linarith only [chart v N _ c e, this]) (hε' v N (i v) c))
  rw [add_mul, mul_add, ENNReal.ofReal_add (by positivity) (by positivity)]
  refine add_le_add ?_ ((Finset.sum_le_sum (g := fun _ => ENNReal.ofReal ((b * (s * N : ℕ) : ℚ) ^ 2 * (3 * η))) fun v _ => ?_).trans_eq ?_)
  · gcongr ENNReal.ofReal (_ * ?_); linarith only [diff (w + t) 6 (w + t) (-3) (by linarith only [all]) (by linarith only [all]), two]
  · refine le_trans (X.G.anti_right ?_) ((zoom v).trans ?_)
    · apply sup_le_sup_right; intro ξ m; apply mem_iSup_of_mem v; exact m
    gcongr ENNReal.ofReal (_ * ?_); linarith only [diff (e + t) 3 t (-3) (by linarith only [all]) (by linarith only [all]), one]
  · rw [Finset.sum_const, ← ENNReal.ofReal_nsmul, nsmul_eq_mul, Finset.card_univ]; congr 1; ring

theorem generate (pw : 0 ≤ w) (pt : 0 < t) (big : Fintype.card κ * w < w + t) {ε : ℝ} (pε : 0 < ε) : ∃ δ > (0 : ℝ), ∀ σ W (C : ℚ), IsUnit σ → X.IsSection σ W →
    (∀ c, W (𝔅 c) ≤ w * P.lam c + C * 𝔅.e c) → ∃ (g : κ → 𝔾) (τ : κ → E), (∀ v, τ v ∈ P.twist (g v)) ∧
      ∀ D D', IsPolytope D → IsPolytope D' → (∀ c, D (𝔅 c) ≤ (w + t) * P.lam c) →
      (∀ c, t * P.lam c - δ * P.h c ≤ D' (𝔅 c)) → ∀ᶠ M : ℚ in atTop,
        X.G (X.Γ (D + (M : ℝ) • 𝔅.A)) (⨆ v, (X.Γ (D' + (M : ℝ) • 𝔅.A)).map (X.act (g v • (σ * X.x (-(w • τ v)))))) ≤ .ofReal (M ^ 2 * ε) := by
  have pκ : (0 : ℚ) < Fintype.card κ := mod_cast Fintype.card_pos
  obtain ⟨s, ps, l⟩ := exists_between (lt_min pt (div_pos (sub_pos.2 big) pκ))
  rw [lt_min_iff, lt_div_iff₀ pκ] at l
  obtain ⟨δ, ⟨pδ, δs⟩, C', D₀, k, pk, hD, hk, h⟩ := (Eventually.and (Ioo_mem_nhdsGT ps) <|
    P.exists_small (w := w + s) (t := t - s) (η := ε / 32 / (2 + 3 * Fintype.card κ)) sym fix (by linarith) (by linarith) (by linarith) (by positivity)).exists
  refine ⟨δ, by positivity, fun σ W C unit hσ hW => ?_⟩
  obtain ⟨φ, e⟩ := P.exists_unit s |C + C'|
  have le (c) := mul_le_mul_of_nonneg_right (Rat.cast_le.2 δs.le) (P.nonneg c)
  obtain ⟨g, τ, twist, inside, μ, pμ, small⟩ := h _ _ (unit.mul (X.x.val_isUnit φ)) (hσ.mul (X.isSection_x φ)) fun c => by
    poles [hW c, e c, le c, mul_le_mul_of_nonneg_right (Rat.cast_le.2 (le_abs_self (C + C'))) (𝔅.e_nonneg c)]
  rw [mul_div_cancel₀ _ (by positivity)] at small
  refine ⟨g, τ, twist, fun D D' p p' l l' => ?_⟩
  have one := nakayama pk (fun ψ n => by
    rw [Submodule.map_iSup]
    refine iSup_mono fun v => ?_
    rintro _ ⟨_, ⟨ξ, m, rfl⟩, rfl⟩
    exact ⟨X.x ψ • ξ, (X.isSection_x ψ).mem_V m (by simpa), by simp only [act_apply, ← mul_smul, (X.commute ψ _).eq]⟩) pμ (by positivity) small
  have two := eventually_global (𝔅 := 𝔅) (P := ⨆ v, (X.V 𝔅 D₀).map (X.act (g v • (σ * X.x φ * X.x (-((w + s) • τ v))))))
    (fun v => (hσ.mul (X.isSection_x (-(w • τ v)))).smul sym (g v)) p p' pk
    (fun c => by poles [l c, hk c]) (half_pos pε) <| iSup_mono fun v => by
      rintro _ ⟨ξ, m, rfl⟩
      refine ⟨(g v • X.x (φ - s • τ v)) • ξ, ((X.isSection_x _).smul sym _).mem_V m ((MulAction.surjective (g v)).forall.2 fun c => ?_), by
        simp only [act_apply, ← mul_smul, ← smul_mul', mul_assoc, ← AddChar.map_add_eq_mul]; congr 4; module⟩
      rw [fix.push_val, inv_smul_smul, lin_apply, map_sub, Val.map_rat]
      have ps : (0 : ℝ) ≤ s := by positivity
      poles [e c, hD (g v • c), l' (g v • c), mul_le_mul_of_nonneg_left (inside v c) ps, mul_nonneg ps (P.nonneg c), mul_nonneg (abs_nonneg (C + C' : ℝ)) (𝔅.e_nonneg c)]
  filter_upwards [one, two] with M one two
  grw [two, one, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact le_of_eq (congrArg _ (by ring))

theorem generate' (pw : 0 ≤ w) (pt : 0 < t) (big : Fintype.card κ * w < w + t) {ε : ℝ} (pε : 0 < ε) : ∃ δ > (0 : ℝ), ∀ σ W (C : ℚ), IsUnit σ → X.IsSection σ W →
    (∀ c, W (𝔅 c) ≤ w * P.lam c + C * 𝔅.e c) → ∃ (g : κ → 𝔾) (τ : κ → E), (∀ v, τ v ∈ P.twist (g v)) ∧
      ∀ D D' (C : ℕ), IsPolytope D → IsPolytope D' → (∀ c, D (𝔅 c) ≤ (w + t) * P.lam c + C * 𝔅.e c) → (∀ c, t * P.lam c - δ * P.h c ≤ D' (𝔅 c)) → ∀ᶠ M : ℚ in atTop,
        X.G (X.Γ (D + (M : ℝ) • 𝔅.A)) (⨆ v, (X.Γ (D' + (M : ℝ) • 𝔅.A)).map (X.act (g v • (σ * X.x (-(w • τ v)))))) ≤ .ofReal (M ^ 2 * ε) := by
  obtain ⟨δ, pδ, h⟩ := P.generate sym fix pw pt big (half_pos pε)
  refine ⟨δ, pδ, fun σ W C u s l => ?_⟩
  obtain ⟨g, τ, twist, h⟩ := h σ W C u s l
  refine ⟨g, τ, twist, fun D D' C p p' l l' => ?_⟩
  filter_upwards [h (D + lin (C • (𝔅.ϖ + 𝔅.ϖ'))) D' (by fun_prop) p' (fun c => by simpa [Point.e, ← sub_eq_add_neg, mul_add, le_sub_iff_add_le, -neg_add_rev] using l c) l',
    X.eventually_shift 𝔅 p C (half_pos pε)] with M a b
  refine (X.G.triangle _ _ _).trans ((add_le_add b a).trans_eq ?_)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← mul_add, add_halves]

end Models
end FormsAsCovers.Blur.Periods
