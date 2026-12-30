import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.LineHeights.FullRankRow
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Towers.LargerTower
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.TowerDescent.Ratios

namespace FormsAsCovers.Blur.Lines
open GaussianFoundations.Laurent QuaternionForms Set Function Filter Topology Grand Grand.Variety FormsAsCovers.Blur.True
open Submodule (span subset_span span_le)
open scoped Pointwise
open Powers (drift)

variable {K F σ : Type} [OpField K] [OpField F] [Consts K F] [Serves K F] [Fintype σ] {d : ℕ} [NeZero d] {X : Tower K F late σ d} {s s' : F} {ε : ℝ}

theorem isRational_of_le (h : ∀ ε > 0, ∃ a b, (∃ t, X.IsRatio t ε a) ∧ (∃ t, X.IsRatio t ε b) ∧ ∀ Λ P, drift K Λ P s ≤ drift K Λ P a + drift K Λ P b) :
    X.IsRational s := fun ε p => by
  obtain ⟨θ, z, k⟩ := Tower.exists_precision (X := X) p
  have z' : 0 < θ / 11 := by positivity
  obtain ⟨a, b, ⟨_, x⟩, ⟨_, y⟩, le⟩ := h _ z'
  obtain ⟨T, T0, x, y⟩ := ((eventually_gt_atTop 0).and ((x.eventually_drift z').and (y.eventually_drift z'))).exists
  have pos : Pos (const σ (T : ℚ)) := fun _ => Nat.cast_pos.2 T0
  exact ⟨_, k pos (mul_pos X.v_pos (pos.monomial d)) le_rfl ((x.and y).mono fun i l => ((le ..).trans (add_le_add l.1 l.2)).trans_lt (by linarith))⟩

variable (X) in
def rational : Submodule Kᵐᵒᵖ F where
  carrier := {s | X.IsRational s}
  zero_mem' _ p := ⟨0, 1, by simpa using X.const_mem 1, 0, zero_mem _, isUnit_one, by simpa using p.le⟩
  add_mem' a b := isRational_of_le fun ε p => ⟨_, _, a ε p, b ε p, fun _ _ => Powers.drift_add⟩
  smul_mem' c s a := isRational_of_le fun ε p => ⟨_, _, a ε p, a ε p, fun _ _ =>
    (Powers.drift_le_of_mem (N := {s}) (Submodule.smul_mem _ c (subset_span rfl))).trans (le_add_of_nonneg_right (excess_nonneg ..))⟩

theorem rational_mul (a : s ∈ rational X) (b : s' ∈ rational X) : s * s' ∈ rational X :=
  isRational_of_le fun ε p => ⟨_, _, a ε p, b ε p, fun _ _ => Powers.drift_mul⟩

theorem rational_of_copy {g : 𝔖} (a : g • s ∈ rational X) : s ∈ rational X :=
  isRational_of_le fun ε p => ⟨_, _, a ε p, a ε p, fun _ _ => (Powers.drift_copy g).ge.trans (le_add_of_nonneg_right (excess_nonneg ..))⟩

theorem rational_of_scalars {a b c c'} (m : c ∈ X.scalars a) (m' : c' ∈ X.scalars a) (h : IsScalar b) (inv : b * c = 1) : b * c' ∈ rational X := fun ε p => by
  have mem {c} (m : c ∈ X.scalars a) : UltraPower.diag late c ∈ X.𝒜 (real a) := X.scalar_mem (.of_forall fun _ => by rwa [approx_rat])
  refine ⟨_, _, mem m, _, mem m', (X.scalar m).1.map _, ?_⟩
  rw [((h.mul (X.scalar m')).map _).ev_eq, ((X.scalar m).map _).odd_eq_self, ← map_mul, ((X.scalar m').commute c).right_comm, inv]
  simpa using p.le

omit [NeZero d] in
theorem exists_sample {J : Type} {U : Ultrafilter J} (X : Tower K F U σ d) {a t} (pos : Pos t) (z : 0 < ε) : ∃ θ > 0, ∀ (c q : F) (N : Set F) m, IsScalar c → Spreads K q N m →
    N.Finite → 0 ≤ m → (∀ᶠ j in U, excess K (X.κ j) (tens ({c} * N) (X.pad t j)) (od '' X.pad a j) ≤ θ) →
      ∀ᶠ j in U, ∃ (p u : F) (g : 𝔖), g • p ∈ span Kᵐᵒᵖ (X.pad a j) ∧ IsUnit u ∧ ‖p + u * q‖ ≤ ε * m := by
  have z := div_pos z three_pos
  obtain ⟨r, lr⟩ := exists_nat_one_div_lt z
  obtain ⟨θ, θ0, lθ⟩ := exists_pos_mul_lt z (r + 1 + 1)
  obtain ⟨w, w0, lw, w1⟩ : ∃ w > 0, w ≤ X.v * monomial d t ∧ w ≤ 1 := ⟨_, lt_min (mul_pos X.v_pos (pos.monomial d)) one_pos, min_le_left .., min_le_right ..⟩
  refine ⟨_, half_pos (mul_pos w0 θ0), fun c q N m C row fin m0 k => ?_⟩
  filter_upwards [k, stable_lower (X.stable pos) w0 lw (sub_lt_self 1 z)] with j k full
  obtain ⟨s, -, unit, g, y, ny, h⟩ := exists_unit_denominator (K := K) (θ := θ) ((finite_singleton c).mul fin) (X.finite t j) (X.finite a j)
    (mul_pos (Nat.cast_pos.2 (X.κ_pos j)) w0) (by
      refine lt_of_mul_lt_mul_left ((mul_excess_le w0 w1 _).trans_lt ?_) w0.le
      rw [one_mul, mul_one]; linarith [mul_pos w0 θ0]) r.succ_pos
  have spread : Spreads K (ev q) (ev '' N) m := row.map (K' := K) (ev : K →+* K) (ev : F →+* F) fun a => (map_ev (emb K F) a).symm
  obtain ⟨p, i, u, inv, l⟩ := spread.exists_near (σ := c * od s) (y := y) (S := span Kᵐᵒᵖ ((g • ·) '' X.pad a j)) (C.1.mul (unit.map od)) <| by
    rintro _ ⟨a, i, rfl⟩
    rw [mul_assoc, ← (commute_evenEmbedding_oddEmbedding a s).eq, ← mul_assoc, ← C.ev_eq, ← map_mul]; exact h _ (mul_mem_mul (mem_singleton c) i)
  obtain ⟨γ, e⟩ : ∃ γ : 𝔖, ev q = γ • q := exists_move_eq GaussianFoundations.TestsBoundedBy.even q
  refine ⟨γ⁻¹ • p, γ⁻¹ • u, g⁻¹ * γ, by simpa only [mul_smul, smul_inv_smul, image_image, inv_smul_smul, image_id'] using copy_mem_span g⁻¹ i, by simpa, ?_⟩
  rw [← rank_smul γ, smul_add, smul_mul', smul_inv_smul, smul_inv_smul, ← e]
  refine l.trans (mul_le_mul_of_nonneg_right ?_ m0)
  rw [one_div] at lr; push_cast at ny; linarith

variable [Nonempty σ] {P : ℝ → Set F → Prop} (count : ∀ a, (X.scalars a).Countable) (rat : ∀ {δ N}, P δ N → N ⊆ rational X)
include count rat

theorem exists_passes (wide : X.Widens P) {a} (p : Pos a) (t) (z : 0 < ε) : ∃ δ > 0, ∀ N, P δ N → ∀ C ⊆ X.scalars a, C.Finite → ∀ (g : 𝔖) s,
    g • s ∈ span Kᵐᵒᵖ (C * N) → ∀ᶠ i in late, excess K (X.κ i) (tens {s} (X.pad t i)) (od '' X.pad (a + t) i) ≤ ε := by
  refine (wide.exists_narrow count p t z).imp fun δ => .imp_right fun h N thin C sub fin g s m => ?_
  obtain ⟨c, mem⟩ := X.nonempty p
  obtain ⟨b, B, inv⟩ := (X.scalar mem).exists_inv
  have cancel (s) : c * (b * s) = s := by rw [← mul_assoc, ← (B.commute c).eq, inv, one_mul]
  have le : span Kᵐᵒᵖ (C * N) ≤ (rational X).comap (lmul K b) := span_le.2 <| mul_subset_iff.2 fun c' i s j =>
    show b * (c' * s) ∈ rational X from mul_assoc b c' s ▸ rational_mul (rational_of_scalars mem (sub i) B inv) (rat thin j)
  rw [← cancel s]
  exact h N thin C sub fin c mem _ (rational_of_copy (g := g) (by rw [smul_mul', B.fixed]; exact le m)) g (by rwa [smul_mul', B.fixed, cancel])

theorem exists_section {E : Type} [AddCommGroup E] [Module ℚ E] {D : ℕ} {Y : Numbers E D} {H : Polar σ d Y} {x Γ} (made : X.IsMade H x P Γ)
    (mono : ∀ {δ η N}, δ ≤ η → P δ N → P η N) (z : 0 < ε) :
    ∃ δ > 0, ∀ q N m, P δ N → Spreads K q N m → N.Finite → 0 ≤ m → ∃ p ∈ X.𝒜 (real (1 + 1)), ∃ u, IsUnit u ∧ ‖p + u * UltraPower.diag late q‖ ≤ ε * m := by
  have wide := made.widens mono
  obtain ⟨Θ, J, U, B, f, scalar, -, own, small, -, scalars, -⟩ := made
  have lim {J : Type} {l : Filter J} {N : J → Set F} (h : ∀ δ > 0, ∀ᶠ j in l, P δ (N j)) : Tendsto N l B.narrow :=
    B.tendsto_narrow.2 fun Q q ε p => let ⟨δ, z, k⟩ := small Q q ε p; (h δ z).mono fun _ => k _
  have all := lim (l := (𝓝[>] 0).bind fun δ => 𝓟 {N | P δ N}) (N := id) fun δ z => eventually_bind.2 (nhdsWithin_le_nhds ((eventually_le_nhds z).mono fun _ l _ => mono l))
  have one : Pos (1 : σ → ℚ) := fun _ => one_pos
  obtain ⟨X₀, pads, terms⟩ : ∃ X₀ : Tower K F (Polar.after U) σ d, X₀.pad = H.pad B Θ ∧ ∀ a t ε, Pos a → Pos t → 0 < ε → ∃ δ > 0, ∀ N, P δ N → ∀ C ⊆ X.scalars a, C.Finite →
      ∀ᶠ i in Polar.after U, excess K (X₀.κ i) (tens (C * N) (X₀.pad t i)) (od '' X₀.pad (a + t) i) ≤ ε := ⟨H.tower (lim own) scalar, rfl, fun a t ε p q z => by
    rw [scalars]; exact (eventually_mem_nhdsWithin.and (eventually_bind.1 (all.eventually (H.eventually_terms (lim own) scalar p q z)))).exists⟩
  obtain ⟨θ, θ0, near⟩ := exists_sample X₀ (a := 1 + 1) one z
  refine (terms 1 1 θ one one θ0).imp fun δ => .imp_right fun keeps q N m thin row fin m0 => ?_
  obtain ⟨c, mem⟩ := X.nonempty one
  replace near := near c q N m (X.scalar mem) row fin m0 (keeps N thin {c} (singleton_subset_iff.2 mem) (finite_singleton c))
  obtain ⟨test, onto⟩ := exists_surjective_nat ((σ → ℚ) × ℕ)
  have pass (b : (σ → ℚ) × ℕ) : ∀ᶠ j in Polar.after U, ∀ (g : 𝔖) s, g • s ∈ span Kᵐᵒᵖ (X₀.pad (1 + 1) j) →
      ∀ᶠ i in late, excess K (X.κ i) (tens {s} (X.pad b.1 i)) (od '' X.pad (1 + 1 + b.1) i) ≤ 1 / (b.2 + 1) := by
    obtain ⟨δ, p, h⟩ := exists_passes count rat wide (one.add one) b.1 (Nat.one_div_pos_of_nat (n := b.2))
    refine Polar.eventually_after (.of_forall fun n => (own δ p).mono fun j thin => ?_)
    obtain ⟨C, sub, fin, e⟩ := H.exists_pad B Θ (one.add one) (n, j)
    exact fun g s m => h _ thin C (scalars ▸ sub) fin g s (by rwa [← e, ← pads])
  have (n : ℕ) := (near.and ((finite_Iic n).eventually_all.2 fun k _ => pass (test k))).exists
  choose j close good using this
  choose p u g span unit close using close
  refine ⟨.mk late p, X.mem_of_rat fun t _ => X.mk_im_le fun ε p => ?_, .mk late u, (Pi.isUnit_iff.2 unit).map _, ?_⟩
  · obtain ⟨k, l⟩ := exists_nat_one_div_lt p
    obtain ⟨b, e⟩ := onto (t, k)
    filter_upwards [Nat.hyperfilter_le_atTop (eventually_ge_atTop b)] with n le
    have := good n b le _ _ (span n)
    rw [e] at this; rw [approx_add, approx_rat, approx_rat]; exact this.mono fun _ h => h.trans l.le
  · rw [show UltraPower.diag late q = .mk late fun _ => q from rfl, ← map_mul, ← map_add]
    exact le_of_tendsto' (UltraPower.tendsto_rank late _) close

end FormsAsCovers.Blur.Lines
