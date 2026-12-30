import Gln.GaussianModel.RankTwo.Heights.Poles.OnePoleFrame
import Gln.GaussianModel.RankTwo.Heights.Poles.PartialFractionDimension

namespace RankTwoForms.Heights.Poles
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Set Real
open Fractions (Gen)

variable {Ω E : Lin} [Tensor Ω] [Complete Ω] [Tensor E] [Complete E] [IsRich E] {S : GenericSurface Ω} {j : SitedFieldEmbedding S.const.lin E} (𝒮 : Sizes S j)
  {B X Y : Sys (Fun E)} {i : Fin 2} {ε w H L α d ζ C : ℝ} {n : ℕ}

theorem step (p : 0 < w) (l : w ≤ 1 / 100) (k m : ℕ) (lt : k < m := by simp) : w ^ m ∈ Ioc 0 (w ^ k / 100) :=
  ⟨by positivity, (pow_le_pow_of_le_one p.le (by linarith) lt).trans (by rw [pow_succ]; linear_combination w ^ k * l)⟩

def FlatAt (ε w : ℝ) : Prop := ∀ i H, ∀ z ≤ w ^ 3, ∀ y > 0, ∀ᶠ δ in 𝓝[>] 0, ∀ a b ⦃s Z⦄, a ∈ Icc (w ^ 2) H ∧ b ∈ Icc (w ^ 2) H → Plain (w ^ 3) δ (along i a b) s →
  HasSeed (w⁻¹ ^ 10) (w ^ 2) s → Degrees S j (fun _ => w ^ 3) Z → ∀ᶠ p in 𝒮.late y z z, ∀ R, Flat S j (p.1 * (Z * prod S j s)) p.2 (a * b) R (ε * R)

theorem flatAt (h : PlainFlat S j) : Moderate (FlatAt 𝒮) := by
  refine (flat 𝒮 h).mono fun ε w e _ _ _ h i H z l y y0 => (h H z l y y0).mono fun δ h a b s Z m p seed deg => ?_
  filter_upwards [h _ s Z ((forall_fin i).2 (by simpa only [along_self, along_rev])) p seed deg, 𝒮.eventually_isBaseAt ∅] with p h base R Λ lo hi
  rw [mul_fin i, along_self, along_rev] at h
  have := base.pos
  exact Icc_subset_Icc (by linear_combination ε * p.2 * (lo + hi)) (by gcongr) (h Λ lo)

variable {𝒮}

theorem gen_degrees {a} (g : Gen (𝒮.neutral.image (Fun.const E)) B X) (h : Degrees S j a X) : Degrees S j a B :=
  have s := g.isSub (neutral_le 𝒮)
  have e := (gen_iff.1 g).2.1
  ⟨s.over h.over (e ▸ h.over.pos), fun i Λ l => (le_of_mul_le_mul_left (by simpa only [e] using Height.tilt_isSub _ s h.over l) h.over.pos).trans (h.tilt i Λ l)⟩

theorem gen_size (g : Gen (𝒮.neutral.image (Fun.const E)) B X) (h : 𝒮.HasSize i H X) : 𝒮.HasSize i H B := by
  obtain ⟨_, _, A, ⟨⟨B, b, rfl⟩, ⟨N, -, rfl⟩, l, e, p⟩, rfl, rfl⟩ := g
  exact h.sub b (by simpa using l) (e ▸ p) (by rw [e])

variable (𝒮) in
structure IsPoles (i : Fin 2) (n : ℕ) (α ε L δ : ℝ) (T : Sys (Fun E)) (f : Multiset Member) (B : Sys (Fun E)) : Prop where
  degrees : Degrees S j (fun _ => min ε δ / n) T
  size (k) : 𝒮.HasSize k ε T
  plain : Plain ε δ (along i α 0) f
  skew : ∀ x ∈ f, x.skew ≤ L
  across : (f.map (·.sizeIn i.rev)).sum ≤ ε
  gen : Gen (𝒮.neutral.image (Fun.const E)) B ((T * prod S j f) ^ n)
  hasLinearRelationBound₂ : HasLinearRelationBound 𝒮 (T * prod S j f) n B

theorem IsPoles.degrees_pow {δ T f} (h : IsPoles 𝒮 i n α ε L δ T f B) (o : 1 ≤ (n : ℝ)) : Degrees S j (fun _ => min ε δ) (T ^ n) :=
  (h.degrees.pow n).mono fun _ => by field_simp; rfl

variable (hb : 𝒮.HasBases) (flat : FlatAt 𝒮 ε w) (pole : PoleAt 𝒮 (w ^ 5) L) (w0 : 0 < w) (we : w ≤ ε) (w1 : w ≤ 1 / 100) (n1 : 1 ≤ (n : ℝ)) (nw : n * w ≤ 1)
  (mem : α ∈ Icc w w⁻¹) (d0 : 0 < d)
include hb flat pole w0 we w1 n1 nw mem d0

theorem exists_full (i) (H : ℝ) : ∀ᶠ δ in 𝓝[>] 0, ∀ δ' ∈ Ioc 0 δ, ∃ T f B, IsPoles 𝒮 i n α (w ^ 5) L δ' T f B ∧ ∀ c ∈ Icc (w ^ 2) H, ∀ t,
    Plain (w ^ 4) δ (along i c (w ^ 2)) t → HasSeed (w⁻¹ ^ 10) (w ^ 2) t → ∀ Λ ∈ Icc 0 ((c + n * α) * w ^ 2),
      (1 - 69 * n * ε) * Λ ≤ (surface S j).hull (B * prod S j t) (fun _ => d) Λ := by
  have w5 : w ^ 5 ≤ w := pow_le_of_le_one w0.le (by linarith) (by simp)
  have a0 := w0.trans_le mem.1; have e0 := w0.trans_le we
  obtain ⟨A, A0, pole⟩ := pole i α (Icc_subset_Icc w5 (by gcongr) mem)
  obtain ⟨z, z0, zd, zw⟩ : ∃ z > 0, z ≤ d ∧ z ≤ w ^ 3 := ⟨_, by positivity, min_le_left .., min_le_right ..⟩
  obtain ⟨y, y0, _⟩ := hb z z0 z z0
  filter_upwards [flat i (H + n * α + A) z zw y y0] with δ flat δ' ⟨p, l⟩
  obtain ⟨T, f, v, deg, size, pf, skew, across, pv, newton⟩ := pole (min (w ^ 5) δ' / n) (by positivity)
  obtain ⟨l₁, l₂⟩ := le_min_iff.1 (div_le_self (a := min (w ^ 5) δ') (by positivity) n1)
  obtain ⟨_, -, sized⟩ := 𝒮.exists_hasSize_prod {1}
  obtain ⟨B, gen, cheap, full⟩ := exists_poles 𝒮 ((size 0).mul (sized 0 f (by simpa using pf.main))) e0 n1
  have h : IsPoles 𝒮 i n α (w ^ 5) L δ' T f B := ⟨deg, fun k => (size k).mono l₁, pf.mono le_rfl l₂, skew, across, gen, cheap⟩
  refine ⟨T, f, B, h, fun c ⟨lo, hi⟩ t pt seed Λ ⟨Λ0, le⟩ => ?_⟩
  have c0 : 0 < c := lo.trans_lt' (by positivity)
  have : 0 < n * α := by positivity
  have w4 : w ^ 4 ≤ w ^ 3 / 100 := by linear_combination w ^ 3 * w1
  have := pow_pos w0 4
  obtain ⟨⟨O, κ⟩, base, f₀, f₁, f₂⟩ := ((𝒮.eventually_isBaseAt {B * prod S j t}).and <|
    (flat c (w ^ 2) (by and_intros <;> linarith) (pt.mono (by linarith)) seed (Degrees.one.mono fun _ => by positivity)).and <|
    (flat (c + n * α) (w ^ 2) (by and_intros <;> linarith) ((pt.add ((h.plain.mono le_rfl l).nsmul n)).near
      ((forall_fin i).2 (by simp; linear_combination w ^ 4 * nw + 100 * w4 + 98 * this))) (hasSeed_add seed _)
      ((h.degrees_pow n1).mono fun _ => min_le_of_left_le (pow_le_pow_of_le_one w0.le (by linarith) (by simp)))).and <|
    flat (c + A) (w ^ 2) (by and_intros <;> linarith) ((pt.add (pv.mono l₁ (l₂.trans l))).near
      ((forall_fin i).2 (by simp; linear_combination w ^ 4 * w1 + 100 * w4 + (99 - 1 / 100) * this))) (hasSeed_add seed _)
      (Degrees.one.mono fun _ => by positivity)).exists
  simp only [one_mul, prod_add, prod_nsmul] at base f₀ f₁ f₂
  clear flat pole sized
  have k := base.pos
  have x := full (O * prod S j t) κ (c * w ^ 2) (α * w ^ 2) _ (base.over.mul (over_prod S j t)).top k (by positivity) (by positivity) le_rfl (f₀ _)
    (by convert f₁ _ using 1; exacts [by rw [mul_pow]; ac_rfl, by ring]) fun R l r Y y cov => ?_
  · obtain ⟨q, rfl⟩ : ∃ q, q * ((c + n * α) * w ^ 2) = Λ := ⟨_, div_mul_cancel₀ _ (by positivity)⟩
    have q0 : 0 ≤ q := nonneg_of_mul_nonneg_left Λ0 (by positivity)
    have a := Sys.mul_hull_le (X := B * (O * prod S j t)) (k := (surface S j).const) (Λ := (c * w ^ 2 + n * (α * w ^ 2)) * κ) (by positivity) q0
      ((mul_le_iff_le_one_left (by positivity)).1 le)
    have b := base.upper (Finset.mem_singleton_self _) ((gen_degrees gen ((deg.mul pf.degrees).pow n)).over.mul (over_prod S j t)) (fun _ => zd) Λ0
    rw [div_le_iff₀ k, mul_left_comm O, show q * ((c + n * α) * w ^ 2) * κ = q * ((c * w ^ 2 + n * (α * w ^ 2)) * κ) by ring] at b
    have ze : z ≤ n * ε := zw.trans <| (pow_le_of_le_one w0.le (by linarith) (by simp)).trans (we.trans (le_mul_of_one_le_left e0.le n1))
    refine le_of_mul_le_mul_right ?_ k
    linear_combination q * x + a + b + q * ((c + n * α) * w ^ 2) * κ * ze
  have g0 : 0 < α * w ^ 2 := by positivity
  have R0 : 0 < R := by linarith
  have a := newton Y y (R * κ / 2) (by positivity) (w ^ 2 * κ) (by positivity)
  have b := (Sys.mul_hull_le (X := O * prod S j t * prod S j v) (k := (surface S j).const) (Λ := (c + A) * w ^ 2 * κ) (t := A / (c + A)) (by positivity) (by positivity)
    (div_le_one_of_le₀ (by linarith) (by positivity))).trans (cov _ (over_prod S j v).top _ (by positivity))
  grw [mul_assoc O, ← (f₂ _ _ le_rfl le_rfl).1, show A / (c + A) * ((c + A) * w ^ 2 * κ) = A * (w ^ 2 * κ) by field_simp, zero_mul, add_zero] at b
  grw [← b, Sys.hull_mono (Λ := R * κ / 2 + _) (Λ' := R * κ) (by positivity) (by linear_combination κ / 2 * l),
    show α / A * (A / (c + A) * (((c + A) * w ^ 2 - ε * ((c + A) * w ^ 2)) * κ)) = (1 - ε) * α * w ^ 2 * κ by field_simp,
    show w ^ 5 ≤ ε / 2 by grw [← we, pow_succ]; nth_grw 1 [w1]; linarith] at a
  linear_combination a + ε * κ * r + 3 / 4 * ε * κ * l

theorem exists_thin (i) (sized : ∀ i (s : Multiset Member), (∀ m ∈ s, m.g = 1) → 𝒮.HasSize i (C * (s.map (·.sizeIn i)).sum) (prod S j s)) (C1 : 1 ≤ C)
    (small : 69 * C * n * ε ≤ ζ) (big : 1 / 2 ≤ n * α) (H1 : 1 ≤ H) : ∀ᶠ δ in 𝓝[>] 0, ∀ δ' ∈ Ioc 0 δ, ∃ T f B D, IsPoles 𝒮 i n α (w ^ 5) L δ' T f B ∧
      Degrees S j (fun _ => w) D ∧ ∀ c ∈ Icc 0 H, ∀ t, Plain (w ^ 5) δ (along i c 0) t → (t.map (·.sizeIn i.rev)).sum ≤ w ^ 5 →
        𝒮.Thin i ζ (ζ * H) d (along i (n * α + c) (w ^ 2)) (B * prod S j t * D) ∧
          Under S j d (fun k => (1 + ζ) * along i (n * α + c) (w ^ 2) k) (B * prod S j t * D) := by
  filter_upwards [exists_full hb flat pole w0 we w1 n1 nw mem d0 i (w ^ 2 + H), Ioc_mem_nhdsGT d0] with δ full ⟨δ0, δd⟩ δ' m
  obtain ⟨T, f, B, h, full⟩ := full δ' m
  obtain ⟨s, ps, seed, skew⟩ : ∃ s, _ := let ⟨_, h⟩ := (eventually_seed w0 w1 δ0).exists; Exists.intro (p := fun s =>
    Plain (w ^ 7 / 5) δ (fun _ => w ^ 2) s ∧ HasSeed (w⁻¹ ^ 10) (w ^ 2) s ∧ ∀ x ∈ s, x.skew ≤ 10 * log w⁻¹) _ h
  clear hb flat pole
  have ⟨_, _⟩ := step w0 w1 1 2; have ⟨_, _⟩ := step w0 w1 2 3; have ⟨_, _⟩ := step w0 w1 3 4; have ⟨_, _⟩ := step w0 w1 4 5; have ⟨_, _⟩ := step w0 w1 5 7
  have e0 := w0.trans_le we
  have n5 : n * w ^ 5 ≤ w ^ 4 := by linear_combination w ^ 4 * nw
  have wz : 69 * C * w ≤ ζ := by grw [← small, ← n1, we, mul_one]
  have wC : w ≤ C * w := le_mul_of_one_le_left w0.le C1
  refine ⟨T, f, B, _, h, ps.degrees.mono fun _ => by linarith, fun c ⟨c0, cH⟩ t pt across => ?_⟩
  have p := (h.plain.mono le_rfl m.2).nsmul n |>.add (ps.add pt)
  have room : ∀ k, w ^ 5 + (((n • f + (s + t)).map (·.scale k)).sum) ≤ (1 + ζ) * along i (n * α + c) (w ^ 2) k := by
    have := mul_le_mul (show w ≤ ζ by linarith) (show 1 / 2 ≤ n * α + c by linarith) (by simp) (by linarith)
    have := mul_le_mul_of_nonneg_right (show w ≤ ζ by linarith) (sq_nonneg w)
    refine (forall_fin i).2 ⟨?_, ?_⟩ <;> grw [p.sum_le] <;> simp only [Pi.add_apply, Pi.smul_apply, along_self, along_rev] <;> rw [nsmul_eq_mul] <;> linarith
  have gen : Gen (𝒮.neutral.image (Fun.const E)) (B * prod S j (s + t)) (T ^ n * prod S j (n • f + (s + t))) := by
    have ⟨a, b, c⟩ := gen_iff.1 h.gen
    have o := (sized i _ (ps.add pt).main).over.top
    rw [prod_add S j (n • f), prod_nsmul, ← mul_assoc, ← mul_pow]
    exact gen_iff.2 ⟨a.mul_right o.source, by simp only [Sys.rank_mul, b], c.mul o⟩
  have size (k) := gen_size gen (((h.size k).pow n).mul (sized k _ p.main))
  rw [mul_assoc, ← prod_add, add_comm t]
  refine ⟨⟨gen_degrees gen ((((h.degrees_pow n1).mono fun _ => min_le_left ..).mul (.prod _)).mono room), ⟨_, size i⟩, (size _).mono ?_, ?_⟩, _, _,
    (h.degrees_pow n1).mono fun _ => min_le_of_right_le (m.2.trans δd), (p.mono le_rfl δd).scale_le, fun k => by linarith [room k], gen.isSub (neutral_le 𝒮),
    (gen_iff.1 gen).2.1⟩
  · have := log_nonneg ((one_le_inv₀ w0).2 (by linarith))
    have a : (s.map (·.sizeIn i.rev)).sum ≤ 20 * w := by
      grw [sum_sizeIn_le skew, (ps.sum_le _).trans (show _ ≤ 2 * w ^ 2 by linarith), one_add_log_le w0]; field_simp; norm_num
    simp only [Multiset.map_add, Multiset.sum_add, Multiset.map_nsmul, Multiset.sum_nsmul, nsmul_eq_mul]
    grw [h.across, a, across, show n * w ^ 5 + (20 * w + w ^ 5) ≤ 21 * w by linarith, ← H1] <;> linarith
  rw [mul_fin i, along_self, along_rev]
  have : 0 < n * α + c := by linarith
  refine le_trans (by gcongr; grw [← small, ← C1, mul_one]) (full (w ^ 2 + c) ⟨by linarith, by linarith⟩ _ ((ps.add pt).near ((forall_fin i).2 (by simp; linarith)))
    (hasSeed_add seed _) _ ⟨by positivity, by gcongr ?_ * _; linarith⟩)

end RankTwoForms.Heights.Poles
