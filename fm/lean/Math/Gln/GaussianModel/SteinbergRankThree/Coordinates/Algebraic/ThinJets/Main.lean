import Gln.GaussianModel.SteinbergRankThree.Coordinates.Algebraic.LinearError
import Gln.GaussianModel.SteinbergRankThree.Coordinates.Algebraic.ThinJets.Substitution
import Gln.GaussianModel.SteinbergRankThree.Coordinates.Algebraic.ThinJets.SolutionComparison
import Gln.GaussianModel.SteinbergRankThree.Coordinates.ManySolutions.LeafChange
import Gln.GaussianModel.SteinbergRankThree.Coordinates.Counts.Inequalities

noncomputable section

namespace SteinbergRankThree.Coordinates.Thin
open Filter Topology GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms Half Many Theta

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {J : Type} {A A' : J → Addr → ℝ} {w w' ε η δ s : ℝ}
  (Y : J → K.Sub Unit) (z : Hs)

theorem vec_mem (j) : z.vec j ∈ coefOf z.vec 0 := by
  unfold coefOf; exact (Coef.exists_subset ((Set.finite_range z.vec).union (Set.finite_range (0 : Fin 3 → Cl)))).choose_spec (.inl ⟨j, rfl⟩)

theorem coe_lower : (fun j => (lower (coefOf z.vec 0) z.vec j : Cl)) = z.vec := by simp [lower, vec_mem]

theorem indep_lower : LinearIndependent ℚ_[ℓ] fun j => (lower (coefOf z.vec 0) z.vec j : Cl) := (coe_lower z).symm ▸ z.indep

def solutions (w : ℝ) (A : J → Addr → ℝ) : ℝ := count (adic K (coefOf z.vec 0)) (lower _ z.vec) w (.range fun a => ⟨0, A a, Y a⟩)

theorem isThickness_seen (t : ∀ a, IsThickness (A a)) (p : 0 < s) (g a) : IsThickness (seen g (s • A) a) := ((t a).const_mul p.le).comp_mul g.1

theorem Exceeds.seen (h : Exceeds δ A A') (p : 0 < s) (g) : Exceeds (s * δ) (seen g (s • A)) (seen g (s • A')) := fun a _ k =>
  (mul_add ..).ge.trans (mul_le_mul_of_nonneg_left (h a _ (pos_of_mul_pos_right k p.le)) p.le)

theorem abs_solutions_sub_le [Fintype J] (t : ∀ a, IsThickness (A a)) (t' : ∀ a, IsThickness (A' a)) (p : 0 < w) (q : 0 < w') (h : 0 < s) (g) :
    |solutions Y z (s * w) (seen g (s • A)) - solutions Y z (s * w') (seen g (s • A'))| ≤ (|w ^ 3 - w' ^ 3| + ∑ a, massDist (A a) (A' a)) * s ^ 3 := by
  have i := (indep_lower z).of_comp (v := lower _ z.vec) (coefOf z.vec 0).field.val.toLinearMap
  have e (a) : massDist (seen g (s • A) a) (seen g (s • A') a) = massDist (A a) (A' a) * s ^ 3 := by
    have k (B : Addr → ℝ) : (mass fun u => s * B (u * g.1.1)) = mass B * s ^ 3 := by
      rw [mass_const_mul _ h.le, mass_comp_mul, G.modulus, one_pow, div_one, mul_comm]
    simp only [massDist, sub_mul, ← k, Pi.sup_apply, Pi.inf_apply, mul_max_of_nonneg _ _ h.le, mul_min_of_nonneg _ _ h.le]; rfl
  let μ (A : J → Addr → ℝ) (a) : Mark (coefOf z.vec 0).field K := ⟨0, seen g (s • A) a, Y a⟩
  refine (abs_sub_le _ (solutions Y z (s * w') (seen g (s • A))) _).trans <| (add_le_add
    (abs_count_sub_le_degree _ i (mul_pos h p) (.range (μ := μ A) (isThickness_seen t h g)) (mul_pos h q))
    (abs_count_sub_le (μ := μ A) (ν := μ A') _ i (mul_pos h q) (isThickness_seen t h g) (isThickness_seen t' h g) fun _ => rfl)).trans_eq ?_
  simp only [μ, e, dist_self, mul_zero, add_zero, mul_pow, ← mul_sub, abs_mul, abs_of_pos (pow_pos h 3), ← Finset.sum_mul]; ring

theorem exists_family (t : ∀ a, IsThickness (A a)) :
    ∃ B : ℝ → J → Addr → ℝ, B 0 = A ∧ (∀ a, IsFamily (B · a)) ∧ ∀ δ > 0, Exceeds δ (B (-δ)) A ∧ Exceeds δ A (B δ) := by
  choose C c out using fun a => (t a).compact
  choose f one _ supp b using fun a => exists_continuous_one_zero_of_isCompact (c a) isClosed_empty (Set.disjoint_empty _)
  have k (a u) (p : 0 < A a u) : f a u = 1 := one a (by_contra fun n => (out a u n).not_gt p)
  refine ⟨fun δ a u => A a u - δ * f a u, by simp, fun a => ⟨by have := (t a).continuous; fun_prop, fun _ => ⟨_, (c a).union (supp a),
    .of_forall fun δ u n => ?_⟩⟩, fun δ p => ⟨fun a u h => by simp [k a u h], fun a u h => ?_⟩⟩
  · simpa [image_eq_zero_of_notMem_tsupport (n ∘ .inr)] using out a u (n ∘ .inl)
  · simp [k a u (h.trans_le (sub_le_self _ (mul_nonneg p.le (b a u).1)))]

variable [Finite J]

theorem tendsto_solutions (p : 0 < w) (A) (C : ℝ) :
    Tendsto (fun M => (w ^ 3 * length Y M (point z.vec (stdLevel σ) w A) + C) / M) atTop (𝓝 (w ^ 3 - solutions Y z w A)) := by
  obtain ⟨B, b⟩ := exists_hasBoundedDistortion z.indep
  convert ((tendsto_length Y (over_point A (isLevel_stdLevel σ).poly p b (vec_mem z))).const_mul (w ^ 3)).add (tendsto_id.const_div_atTop C) using 2
  · rw [id]; ring
  · rw [solutions, count_eq_passing, coe_lower]; ring

theorem exists_moves (e : 0 < η) (l : η < δ) (p : 0 < w) (deg : w + δ ≤ w') (h : Exceeds δ A A') :
    (∃ C, ∀ M ≥ 0, ∀ m : ℕ, w' ^ 3 * length Y M (point z.vec (fun _ : σ => m) w' A') ≤
      w ^ 3 * length Y M (thinJetTests σ z η m w A) + (w' ^ 3 - w ^ 3) * M + C) ∧
    ∃ C, ∀ M ≥ 0, ∀ m : ℕ, w' ^ 3 * length Y M (thinJetTests σ z η m w' A') ≤
      w ^ 3 * length Y M (point z.vec (fun _ : σ => m) w A) + (w' ^ 3 - w ^ 3) * M + C := by
  obtain ⟨ρ, ρz⟩ := exists_region z
  obtain ⟨B, b⟩ := exists_hasBoundedDistortion z.indep
  have k : (coefOf z.vec 0).Has z := fun _ => vec_mem z _
  have f : IsFn (coefOf z.vec 0) fun y : Hs => y := by fun_prop
  obtain ⟨r, r₀, r₁, c, c₀, S⟩ := exists_substitution (J := Unit) f (fun _ => isFn_origin) ρ
  replace r₁ : r * height z < 1 := by grw [mem_region_iff_height.1 ρz]; exact r₁
  have const {w} (p : 0 < w) (M m A) : length Y M (jetTestsAlong σ z η (fun _ => z) m w A) = length Y M (point z.vec (fun _ : σ => m) w A) := by
    rw [jetTestsAlong_const, length_copies Y (poly_card_thin η) (nonempty_thin e) (over_point A (.const _) p b (vec_mem z))]
  simp only [← const p, ← const (w := w') (by linarith)]
  exact ⟨exists_move Y f (isFn_point k) k r₀ r₁ c₀ (fun m => (S z ρz _ le_rfl k m).1) e l p deg h,
    exists_move Y (isFn_point k) f k r₀ r₁ c₀ (fun m => (S z ρz _ le_rfl k m).2) e l p deg h⟩

theorem eventually_le_thin (e : 0 < η) (l : η < δ) (p : 0 < w) (deg : w + δ ≤ w') (h : Exceeds δ A A') (t : ∀ a, IsThickness (A' a)) {c}
    (lt : c < w ^ 3 - solutions Y z w' A') : ∀ᶠ M in atTop, ∀ᶠ m in atTop, c ≤ w ^ 3 * length Y M (thinJetTests σ z η m w A) / M := by
  obtain ⟨C, move⟩ := (exists_moves Y z e l p deg h).1
  obtain ⟨B, b⟩ := exists_hasBoundedDistortion z.indep
  have q : 0 < w' := by linarith
  filter_upwards [eventually_gt_atTop 0,
    (tendsto_solutions Y z q A' (-C - w' ^ 3 * 5)).eventually_const_le (u := c + (w' ^ 3 - w ^ 3)) (by linarith)] with M M₀ near
  filter_upwards [Change.eventually_length_le Y 1 t (isCompact_singleton (x := 1)) B q M₀.le] with m cut
  have std := isLevel_stdLevel σ
  replace cut := cut std.poly ((std.tendsto.eventually_ge_atTop m).mono fun _ l => by simpa using Inside.one l) b 1 rfl
  have one : seen 1 A' = A' := by ext; simp [seen]
  simp only [OneMemClass.coe_one, Units.val_one, map_one, mul_one, site_one, one] at cut
  grw [cut] at near
  rw [le_div_iff₀ M₀] at near ⊢
  linarith [move M M₀.le m]

theorem eventually_thin_le (e : 0 < η) (l : η < δ) (p : 0 < w) (deg : w + δ ≤ w') (h : Exceeds δ A A') (t : ∀ a, IsThickness (A a)) {c}
    (lt : w' ^ 3 - solutions Y z w A < c) : ∀ᶠ M in atTop, ∀ᶠ m in atTop, w' ^ 3 * length Y M (thinJetTests σ z η m w' A') / M ≤ c := by
  obtain ⟨θ, l, gap⟩ := exists_between l
  obtain ⟨C, move⟩ := (exists_moves Y z (w := w + (δ - θ)) (w' := w') (A := fun a u => A a u - (δ - θ)) (A' := A') e l (by linarith) (by linarith)
    fun a u p => by linarith [h a u p]).2
  obtain ⟨C', cut⟩ := exists_fixed Y (indep_lower z) t p (lt_add_of_pos_right w (sub_pos.2 gap)) (sub_pos.2 gap)
  filter_upwards [eventually_gt_atTop 0,
    (tendsto_solutions Y z p A (C + C')).eventually_le_const (u := c - (w' ^ 3 - w ^ 3)) (by linarith)] with M M₀ near
  filter_upwards [cut M M₀.le] with m cut
  rw [coe_lower] at cut
  rw [div_le_iff₀ M₀] at near ⊢
  linarith [move M M₀.le m]

end SteinbergRankThree.Coordinates.Thin

namespace SteinbergRankThree.Coordinates.Theta
open Filter Topology GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms Half

variable [Datum] {σ : Scale} (K : Lin) [Tensor K] [ValuedField K] [AdicField σ K] {J : Type} {A : J → Addr → ℝ} {w ε : ℝ}

theorem steep_abs_length_le [Finite J] {A₁ : J → Addr → ℝ} (t₁ : ∀ a, IsThickness (A₁ a)) {w₀ : ℝ} (p₀ : 0 < w₀) (H : ℝ) : ∀ᶠ r in steep,
    ∀ A : J → Addr → ℝ, (∀ a, IsThickness (A a)) → A ≤ A₁ → ∀ w ∈ Set.Icc w₀ H, ∀ s > 0, ∀ g z, ∀ η ∈ Set.Ioc 0 (s * r.1), ∀ Y : J → K.Sub Unit,
      ∀ᶠ M in atTop, ∀ᶠ m in atTop,
        |(s * w) ^ 3 * Many.length Y M (thinJetTests σ z η m (s * w) (Many.seen g (s • A))) / M - conditionsAt g z (s * w) (s • A) Y| ≤ r.2 * s ^ 3 := by
  have := Fintype.ofFinite J
  choose V c out using fun a => (t₁ a).compact
  choose f one _ supp b using fun a => exists_continuous_one_zero_of_isCompact (c a) isClosed_empty (Set.disjoint_empty _)
  have t₂ (a) := (t₁ a).add (.of_support (f a).continuous (supp a))
  choose C lip using fun a => (t₂ a).exists_massDist_le
  filter_upwards [steep_small (half_pos p₀), steep_small one_half_pos, steep_lt (2 * (7 * H ^ 2 + ∑ a, C a))]
    with ⟨θ, ε⟩ ⟨θ₀, θw⟩ ⟨_, θ₁⟩ θε A t less w ⟨lo, hi⟩ s s₀ g z η ⟨η₀, le⟩ Y
  obtain ⟨δ, rfl⟩ : ∃ δ, δ / 2 = θ := ⟨2 * θ, by simp⟩
  dsimp only at θ₀ θw θ₁ θε le ⊢
  have p := p₀.trans_le lo
  have δ₀ : 0 < δ := by linarith
  have k (a u) (p : 0 < A a u) : f a u = 1 := one a (by_contra fun n => (out a u n).not_gt (p.trans_le (less a u)))
  let B (r : ℝ) (a u) := A a u - r * f a u
  have top {r} (h : |r| ≤ δ) (a u) : B r a u ≤ A₁ a u + f a u := by dsimp only [B]; nlinarith [abs_le.1 h, (b a u).1, less a u]
  have T {r} (h : |r| ≤ δ) (a) : IsThickness (B r a) := (t₂ a).of_le (by have := (t a).continuous; fun_prop) fun u => (top h a u).trans
  have small {r} (h : |r| ≤ δ) : |(w + r) ^ 3 - w ^ 3| + ∑ a, massDist (B r a) (A a) < ε := by
    have x (a) : massDist (B r a) (A a) ≤ C a * δ := lip a (T h a) (t a)
      (fun u => le_max_of_le_left (max_le (top h a u) (le_add_of_le_of_nonneg (less a u) (b a u).1)))
      fun u => by simpa [B, abs_of_nonneg (b a u).1] using mul_le_mul h (b a u).2 (b a u).1 δ₀.le
    obtain ⟨i, j⟩ := abs_le.1 (h.trans (by linarith : δ ≤ w))
    have y : |3 * w ^ 2 + 3 * w * r + r ^ 2| ≤ 7 * H ^ 2 := abs_le.2 ⟨by nlinarith only [i, j, hi, p], by nlinarith only [i, j, hi, p]⟩
    grw [Finset.sum_le_sum fun a _ => x a, ← Finset.sum_mul, show (w + r) ^ 3 - w ^ 3 = (3 * w ^ 2 + 3 * w * r + r ^ 2) * r by ring, abs_mul, y, h]
    linarith
  have l : η < s * δ := by linarith
  have near {r} (h : |r| ≤ δ) := abs_lt.1 <| (Thin.abs_solutions_sub_le Y z (w := w + r) (T h) t (by linarith [abs_le.1 h]) p s₀ g).trans_lt
    (mul_lt_mul_of_pos_right (small h) (pow_pos s₀ 3))
  have up := (abs_of_pos δ₀).le
  have down := (abs_neg δ).trans_le up
  have gap : Thin.Exceeds δ A (B δ) := fun a u h => by simp [B, k a u (h.trans_le (sub_le_self _ (mul_nonneg δ₀.le (b a u).1)))]
  have gap' : Thin.Exceeds δ (B (-δ)) A := fun a u h => by simp [B, k a u h]
  have eq : conditionsAt g z (s * w) (s • A) Y = (s * w) ^ 3 - Thin.solutions Y z (s * w) (Many.seen g (s • A)) := rfl
  simp only [abs_le, le_sub_iff_add_le, sub_le_iff_le_add, eventually_and]
  exact ⟨Thin.eventually_le_thin Y z η₀ l (mul_pos s₀ p) (mul_add ..).ge (gap.seen s₀ g) (Thin.isThickness_seen (T up) s₀ g)
      (by linarith [(near up).2]),
    Thin.eventually_thin_le Y z (w := s * (w + -δ)) η₀ l (mul_pos s₀ (by linarith)) (by linarith) (gap'.seen s₀ g)
      (Thin.isThickness_seen (T down) s₀ g) (by linarith [(near down).1])⟩

theorem abs_length_le [Finite J] (t : ∀ a, IsThickness (A a)) (p : 0 < w) (e : 0 < ε) {C : Set G} (_ : IsCompact C) (ρ : ℕ) :
    ∃ η₀ > 0, ∀ s > 0, ∀ g ∈ C, ∀ z ∈ region Hs ρ, ∀ η ∈ Set.Ioc 0 (s * η₀), ∀ Y : J → K.Sub Unit, ∀ᶠ M in atTop, ∀ᶠ m in atTop,
      |(s * w) ^ 3 * Many.length Y M (thinJetTests σ z η m (s * w) (Many.seen g (s • A))) / M - conditionsAt g z (s * w) (s • A) Y| ≤ ε * s ^ 3 :=
  let ⟨η, h, q⟩ := (((steep_const e).eventually (steep_abs_length_le K t p w)).and self_mem_nhdsWithin).exists
  ⟨η, q, fun s s₀ g _ z _ => h A t le_rfl w ⟨le_rfl, le_rfl⟩ s s₀ g z⟩

end SteinbergRankThree.Coordinates.Theta
