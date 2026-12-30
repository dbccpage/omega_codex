import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.Slices.Product.Main
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.GenericPoint.Main
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.DefinableSubspaces.SpanImageApproximation
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.Slices.SingleSlice.GoodFiltration
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.Slices.SingleSlice.FiltrationPresentation

namespace FormsAsCovers.Summit.Products.Lat
open Grand.Limit Filter Topology Finset Stage

variable {P ι : Type} [Divisors P] {d : ℕ} [NeZero d] {X : Summit.Model P d} {H : (convex P).Convex} {F : Frame ι X H} {𝓢 : Profiles}
  {τ₁ t₂ τ₂ : 𝓢.Ψ → ι → Transport.Test H} {β N : ℝ} {q : ℕ} {K : Rounding F.first} {K' : Rounding F.second} (U : Setup F) [∀ E, U.Fits (K.both K' E)]

open SingleSlice

set_option maxHeartbeats 1000000 in
theorem small_slice {q₁ n Λ₁ ε β₀ b} (full : F.IsFull) (roofs : HasRoofs X F.n₀) (large : Generic.IsHuge U q₁ n Λ₁) (sound : ∀ E, (K.both K' E).IsGood F.first b)
    (εp : 0 < ε) (le : Λ₁ ^ 30 * ε ≤ 1)
    (pieces : HasDepth F 𝓢 τ₁ t₂ τ₂ β₀ q₁ (Λ₁ ^ 30) ε q) (β₀p : 0 < β₀) (eq : β₀ * Steps.twoFactorBound U.C = β) (wide : 2 * F.centre (grid q 1 1 1) + F.span (grid q 1 1 1) < q)
    (b₁ : ∀ ψ, F.Bounds U.w (τ₁ ψ) U.A) (b₂ : ∀ ψ, ∀ τ ∈ [t₂ ψ, τ₂ ψ, fun n => t₂ ψ n ∘ₗ Rough.shift (F.one.deg n)], F.Bounds (grid q 1 1 1) τ N)
    (mean : ∀ ⦃ψ n p χ⦄, 𝓢.IsMean (n := n) ψ p χ → τ₁ ψ = ∑ i, p i • τ₁ (χ i)) (reg : ∀ E, ∀ x ∈ [F.first, F.second], (K.both K' E).IsReg x U.C (U.D x.r))
    (embeds : ∀ t ≤ 1, ∀ E, (K.both K' E).Embeds .one (4 * (d + 1))⁻¹ t (n t)) :
    ∀ (pos : 0 ≤ ε) (small : U.C₁ * ε ≤ 1 / 2), ∃ k > 0, ∀ Λ > (0 : ℝ), ∃ γ > 0, ∀ ⦃E g M l κ A B m Q⦄, g .slow = 1 →
      l ∈ Set.Icc (2 * (d + 1) : ℝ)⁻¹ (2 * (d + 1)) → κ ∈ Set.Icc Λ⁻¹ Λ → 0 < m → 𝓢.Slice (1 / 2) Q →
      (∀ ψ, Q ψ → letI Δ : Deform F := ⟨U, τ₁ ψ, b₁ ψ, ε, pos, small⟩; Δ.Ready (K.both K' E) g (k * q) M l κ A B m (γ * m) ∧
        ∀ ⦃E'⦄ (c : Lat.Copy E E'), c.IsPrepared → Δ.Ready (K.both K' E') g (k * q) M l κ ((c.both K K').map g A) ((c.both K K').map g B) m (γ * m)) →
      𝓢.Slice (1 / 2) fun ψ => Q ψ ∧ letI v := Margins.value (W := K.on (K'.on E)) ⟨q, 0, ε, 0, 0, 0, 0, 0, l + ε * U.C₀⟩ (t₂ ψ) (τ₂ ψ) g; |v B - v A| ≤ 10 * β * ε * m := by
  obtain ⟨C₀, C₀p, steps⟩ := Generic.exists_product_le U large εp le pieces β₀p sound b₁ b₂ reg embeds
  have βp := mul_pos β₀p (one_pos.trans_le (Steps.one_le_twoFactorBound U.C))
  rw [eq] at steps βp
  replace embeds t l : ∃ k, ∀ E, (K.both K' E).Embeds .one (4 * (d + 1))⁻¹ t k := ⟨_, embeds t l⟩
  obtain ⟨C₁, -, ends⟩ := exists_value_le U q N C₀p
  obtain ⟨C₂, near⟩ := exists_value_near U q N
  have suits E : (K.both K' E).Suits U q := ⟨K.isFine_both .., reg E, wide⟩
  have dp := d.cast_nonneg (α := ℝ)
  have room : 0 < (2 * (d + 1) : ℝ)⁻¹ - (3 * (d + 1) : ℝ)⁻¹ := sub_pos.2 (inv_strictAnti₀ (by positivity) (by linarith))
  obtain ⟨ε₁, -, ε₂, -⟩ := large.small εp le
  intro pos small
  obtain ⟨_, qp, dvd, δ, δp, steps⟩ := steps pos small
  obtain ⟨k, rfl⟩ := exists_eq_mul_left_of_dvd dvd
  have kp : 0 < k := Nat.pos_of_mul_pos_right qp
  refine ⟨k, kp, fun Λ Λp => ?_⟩
  obtain ⟨C, ranges, big, long⟩ := ((eventually_ranges (fun E => reg E _ (.tail _ (.head _))) embeds qp).and ((eventually_ge_atTop Λ).and (eventually_ge_atTop (2 * (d + 1) : ℝ)))).exists
  obtain ⟨ρ, ρp, hρ⟩ := pick (tiny (2 * C₁) (mul_pos βp εp))
  obtain ⟨γ₀, γ₀p, stairs⟩ := exists_stairs U full roofs (fun E x m => (reg E x m).slopes) (fun ψ => ⟨U, τ₁ ψ, b₁ ψ, ε, pos, small⟩) (fun E g I h ψ n p χ m =>
    Deform.sum_φ_le ⟨U, τ₁ ψ, b₁ ψ, ε, pos, small⟩ (fun j => b₁ (χ j)) (fun j _ => 𝓢.nonneg m j) (𝓢.sum m) (mean m) h) C δp ρp
  obtain ⟨γ, γp, γ₁, γ₂⟩ := pick ((tiny 2 γ₀p).and (tiny (4 * C₂) (mul_pos βp εp)))
  refine ⟨γ, γp, fun E g M l κ A B m Q flat hl hκ mp slice ready => ?_⟩
  have slow := flat.ge
  obtain ⟨χ, hχ, -⟩ := slice.most (by norm_num)
  have r := (ready χ hχ).1; have error := mul_pos γp mp
  obtain ⟨ζ, ζp, trim, hζ⟩ := pick ((eventually_ready F r.one_le qp l κ (show m < 11 / 10 * m by linarith) (lt_two_mul_self error)).and (tiny 1 error))
  obtain ⟨A', B', le, calm, calm', a, b⟩ := SingleSlice.exists_trimmed (K.trims K' E) r.left.isDef r.right.isDef r.sum.le (k * q) ζp
  have slope : l + ε * U.C₀ ∈ Set.Icc (3 * (d + 1) : ℝ)⁻¹ (3 * (d + 1)) := ⟨by linarith only [hl.1, room, mul_pos εp U.C₀_pos], by linarith only [hl.2, ε₂, dp]⟩
  have sl := (abs_of_nonneg (le_trans (by positivity) slope.1)).trans_le slope.2
  have sε : |ε| ≤ 1 := by rwa [abs_of_pos εp]
  obtain ⟨R, stairs⟩ := stairs (M := M) (l := l) (κ := κ) (m := 11 / 10 * m) (fun ψ E => ranges E _ l κ rfl
    ⟨show 1 + U.C₁ * ε ≤ _ by linarith only [small, (inv_le_iff_one_le_mul₀ (by positivity)).1 hl.1], hl.2.trans long⟩
    ⟨(inv_le_iff_one_le_mul₀' (Λp.trans_le big)).1 ((inv_anti₀ Λp big).trans hκ.1), hκ.2.trans big⟩) (by positivity) calm calm' slice fun ψ h =>
    have more : 2 * (γ * m) ≤ γ₀ * (11 / 10 * m) := by linarith only [mul_le_mul_of_nonneg_right γ₁ mp.le, error]
    have fine := K.isFine_both K'
    ⟨ready_mono (trim (ready ψ h).1 a b le) more, fun _ c prep =>
      ready_mono (trim ((ready ψ h).2 c prep) (a.copy (fine _) (fine _) _) (b.copy (fine _) (fine _) _) (Transfer.mono _ g le)) more⟩
  obtain ⟨t, tp, steps⟩ := steps R
  obtain ⟨τ, τp, hτ, hR⟩ := pick ((tiny 1 (show 0 < t * (2 * (11 / 10 * m)) by positivity)).and (tiny R (show 0 < ρ * (11 / 10 * m) by positivity)))
  obtain ⟨f, fp, D, c, bridge, Y, S, prep, halves, low, high, slice⟩ := stairs τ τp
  refine slice.mono fun ψ ⟨hψ, good, most⟩ => ⟨hψ, ?_⟩
  obtain ⟨t', t'p, steps⟩ := steps slope ψ
  obtain ⟨D', c₁, p, rel, prep₁, relates, covered⟩ := exists_related full S (k * q)
    (fun n => Dir.fast.by ((n + 1 : ℕ) * f) + grid (k * q) (F.r₁ + F.r₂ + 1) (F.r₁ + F.r₂ + 1) 0) (show 0 < t' * (2 * (11 / 10 * m)) by positivity)
  have later {Δ x y D''} (h : AllGood S Δ l (k * q) x y τ) (c₂ : Lat.Copy D' D'') :=
    h _ (prep₁.trans c₂) ((S.copy (c₁.both K K')).copy (c₂.both K K')) (Second.same_trans c₁ c₂ S.left) (Second.same_trans c₁ c₂ S.right)
  let v := Margins.value (W := K.on (K'.on D)) ⟨q, 0, ε, 0, 0, 0, 0, 0, l + ε * U.C₀⟩ (t₂ ψ) (τ₂ ψ) g
  have key (σ : ℝ) (hσ : |σ| ≤ 1) : σ * (v ((c.both K K').map g B') - v ((c.both K K').map g A')) ≤ 2 * (2 * β * ε * (2 * (11 / 10 * m))) + C₁ * (ρ * (11 / 10 * m)) := by
    obtain ⟨D'', c₂, z, unit, h⟩ := steps (S.copy (c₁.both K K')) p rel (by simpa) fp (2 * (11 / 10 * m)) (by positivity) relates (fun _ c₂ =>
      ⟨covered c₂, fun z u => regular_mono (later good c₂ z u).1 ((one_mul τ).ge.trans hτ), most.mono fun _ h z u => (later h c₂ z u).2⟩) σ hσ
    have null {G I} (h : (K.both K' D).Def G I) : gap G ((c₂.both K K').map G ((c₁.both K K').map G I)) (((c₁.trans c₂).maps_both K K').map G I) = 0 := by
      rw [← both_map]; exact gap_eq_zero.2 ⟨(Second.same_trans c₁ c₂ h).ge, (Second.same_trans c₁ c₂ h).le⟩
    exact ends (S := (S.copy (c₁.both K K')).copy (c₂.both K K')) ((c₁.trans c₂).maps_both K K') (((prep₁.trans c₂).pow _).pow _) (suits _) (suits _) slow (halves_coarse halves kp)
      (by rw [← low]; exact null S.left) (by rw [← low, ← high]; exact null S.right) kp (later good c₂ z unit).1 hR sε sl hσ (b₂ ψ) h
  have r' := trim r a b le
  have shut {I e} (h : (K.both K' E).HasSmallQuotientKernels g (k * q) I (e / M) e) (x : γ * m ≤ e) (y : e ≤ 2 * (γ * m)) := (isShut_of_le h r.one_le (error.le.trans x) y).coarse kp
  have two := (lt_two_mul_self error).le
  have close := near (c.maps_both K K') ((prep.pow _).pow _) (suits _) (suits _) slow ⟨shut r.left le_rfl two, shut r'.left two le_rfl, a.onGrid kp (by linarith only [hζ, two])⟩
    ⟨shut r.right le_rfl two, shut r'.right two le_rfl, b.onGrid kp (by linarith only [hζ, two])⟩ sε sl (b₂ ψ)
  rw [← both_map] at close
  have up := key 1 (by simp); have down := key (-1) (by simp)
  simp only [v, abs_le] at up down close ⊢
  constructor <;> linarith only [up, down, close.1, close.2, mul_le_mul_of_nonneg_right γ₂ mp.le, mul_le_mul_of_nonneg_right hρ mp.le, mul_pos (mul_pos βp εp) mp]

end FormsAsCovers.Summit.Products.Lat
