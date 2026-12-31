import Gln.GaussianModel.RankTwo.Heights.Frames.Exact.LangtonLattices
import Gln.GaussianModel.RankTwo.Heights.Frames.Exact.ProportionComparison
import Gln.GaussianModel.RankTwo.MainComponent.Frames.Absorption

noncomputable section
namespace RankTwoForms.Heights
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Points Component ValuedField Set Exact
open Points.Balance (fibreHull)

variable {Ω E : Lin} [Tensor Ω] [Complete Ω] [Tensor E] {S : GenericSurface Ω} {j : SitedFieldEmbedding S.const.lin E} {ℋ : Huge S j} {𝓢 : Surface ℋ.K ℋ.Q.P}
  {a a' b b' c δ ε : ℝ}

theorem Exact.exists_mul_mem (d : 0 < δ) (p : 0 ≤ a) (l : δ ≤ b - a) : ∃ n : ℕ, n * δ ∈ Icc a b :=
  ⟨⌈a / δ⌉₊, (div_le_iff₀ d).1 (Nat.le_ceil _), by grw [(Nat.ceil_lt_add_one (by positivity)).le]; field_simp; linarith⟩

variable (S) in
theorem eventually_exponents (c : ℝ) (p : 0 < a) (q : 0 < b) (l : a < a') (k : b < b') : ∃ r > (0 : ℝ), ∃ R : ℝ, ∀ᶠ x : Stage Ω in stages S, ∀ u : MainLog, ‖u‖ ≤ c →
    ∃ m k : ℕ, k * x.δ ∈ Icc a a' ∧ m * (x.δ * u.1.exp) ∈ Icc b b' ∧ m * x.δ ∈ Icc r R ∧ k * x.δ ∈ Icc r R := by
  refine ⟨min a (b / c.exp), by positivity, max a' (b' / (-c).exp), ?_⟩
  filter_upwards [tendsto_δ.eventually ((small (sub_pos.2 l)).and (small (div_pos (sub_pos.2 k) c.exp_pos)))] with x ⟨⟨d, l⟩, _, k⟩ u le
  have ⟨u0, u1⟩ := MainLog.bounds le
  obtain ⟨n, h⟩ := exists_mul_mem d p.le l
  obtain ⟨m, k⟩ := exists_mul_mem (b := b') (mul_pos d u.1.exp_pos) q.le (by grw [u1, k]; simp)
  exact ⟨m, n, h, k, ⟨min_le_of_right_le (by grw [div_le_iff₀ c.exp_pos, k.1, u1, mul_assoc]),
    le_max_of_le_right (by grw [le_div_iff₀ (Real.exp_pos _), ← k.2, u0, mul_assoc])⟩, min_le_of_left_le h.1, le_max_of_le_left h.2⟩

variable (S) in
theorem eventually_hull_le (R : ℝ) (e : 0 < ε) : ∀ᶠ x in stages S, ∀ m k : ℕ, m * x.δ ≤ R → k * x.δ ≤ R → ∀ Λ ∈ Icc 0 R,
    (x.base S * S.prod (blocks x.δ x.r m k)).hull S.const (Λ * x.κ) ≤ (m * x.δ * (k * x.δ) + ε) * x.κ := by
  apply of_completes
  filter_upwards [Balance.eventually_small (f := fun w => w * (2 * R + w + 1)) (c := ε) (by simpa), small one_pos,
    tendsto_inv_nhdsGT_zero.eventually_ge_atTop (R + 1)] with w l ⟨w0, w1⟩ big
  refine ⟨w, w0, fun σ _ => (small one_pos).mono fun δ ⟨d, _⟩ => .of_forall fun r ε' O κ _ _ h m k a b Λ p => ?_⟩
  have n1 := Stage.n_le (x := ⟨w, ε', δ, r, κ, O⟩) w0 d
  rw [Stage.base]; generalize Stage.n (Ω := Ω) _ = n at n1
  dsimp only at *
  have := sub_le_iff_le_add'.1 (abs_le.1 <| h.hull (n + m) (n + k) (by simp [d]; linarith) (by simp [d]; linarith) Λ ⟨p.1, by linarith [p.2]⟩).2
  simp only [S.prod_add, S.prod_replicate, pow_add, Member.mirror_of, Member.of_zero d, Member.of_one d, Nat.cast_add, add_mul (n : ℝ)] at this
  grw [min_le_left, n1, n1] at this
  rw [← div_le_iff₀ h.pos]
  refine le_trans (le_of_eq ?_) (this.trans (by nlinarith))
  simp only [blocks, S.prod_add, S.prod_replicate, Member.mirror_of]; congr 2; ac_rfl

namespace Huge.Fits
variable (F : ℋ.Fits 𝓢)
include F

theorem eventually_balanced (c R : ℝ) (a0 : 0 < a) (e : 0 < ε) : ∀ᶠ x in stages S, ∀ u M, ‖u‖ ≤ c → ℋ.IsSeed x u M →
    ∀ m k : ℕ, m * x.δ ∈ Icc a R → k * x.δ ∈ Icc a R → ∀ θ > 0,
      letI X := M.toSample₂ * ℋ.plain u (blocks x.δ x.r m k)
      letI μ := k * x.δ * (m * x.δ) * x.κ
      X.BalancedAt ℋ.Q.w θ ε μ ∧ X.BalancedAt ℋ.γ θ (ε + (m * (x.δ * u.1.exp) + ε) / θ) μ := by
  obtain ⟨η, ⟨e0, e1⟩, big⟩ := ((small e).and (tendsto_inv_nhdsGT_zero.eventually_ge_atTop (max (R * c.exp) R))).exists
  filter_upwards [F.eventually_flat c R a0 e, F.eventually_slight c e0, eventually_valid] with x h s ⟨_, _, d, _, k0, _, _⟩ u M le seed m k a b θ t
  have pos : 0 < M.rank * (1 / 2) ^ (blocks x.δ x.r m k).card := mul_pos seed.valid.rank_pos (by positivity)
  obtain ⟨N, n, -, -, eq⟩ := Space.exists_off (X := M.toSample₂ * ℋ.plain u (blocks x.δ x.r m k)) (by simp [seed.valid.rank_toSample]) pos countable_empty
  have ob := (s u M le seed).obeys (j := m) (k := k) (by grw [pairAt_fst d, ← big, ← le_max_left, ← a.2, (MainLog.bounds le).2, mul_assoc])
    (by grw [pairAt_snd d, ← big, ← le_max_right, b.2]) M.toSample₂ (by simp)
  have h := h u M le seed m k a b
  rw [← plain_blocks, pairAt_fst d] at ob
  rw [← eq] at ob h ⊢
  have h : N.toSample₂.BalancedAt ℋ.Q.w θ ε (k * x.δ * (m * x.δ) * x.κ) := by
    rw [fibreHull, le_div_iff₀ (by simpa [n.rank_toSample] using mul_pos k0 n.rank_pos)] at h
    grw [Samp.BalancedAt, ← N.toSample₂.hull_fibre_le_hullAt ℋ.Q.w θ _]; linarith
  refine ⟨h, ?_⟩
  rw [← F.w_eq] at h; rw [← F.g_eq]
  exact (n.balancedAt_gauss (ob.rows (.refl _)) ob.sees h t (by positivity)).mono le_rfl (by gcongr)

theorem bases {I : Type} {𝒰 : Ultrafilter I} {x : I → Stage Ω} {u : I → MainLog} {M : I → _} (t : Tendsto x 𝒰 (stages S)) (v : ∀ i, (x i).Valid S)
    (le : ∀ i, ‖u i‖ ≤ c) (h : ∀ i, ℋ.IsSeed (x i) (u i) (M i)) :
    𝓢.Bases (Q := ℋ.Q.toSample) 𝒰 (fun i => pairAt (x i).δ (x i).r (u i)) (fun i => (M i).toSample₂) fun i => (x i).κ / (u i).1.exp := by
  have hull (i s) {Λ a : ℝ} (l : 0 ≤ Λ) (k : ((x i).base S * S.prod s).hull S.const Λ ≤ a * ((x i).κ / (u i).1.exp)) :
      ((M i).toSample₂ * ℋ.plain (u i) s).hull 𝓢.w Λ ≤ a * ((x i).κ / (u i).1.exp * 𝓢.w ((M i).toSample₂ * ℋ.plain (u i) s).rank) := by
    rw [F.w_eq, ((h i).isLattice s).hull_sysMap ℋ.w_mem ((v i).over_base.mul (S.over_prod s)) l, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right k (ℋ.Q.w.nonneg (Samp.rank_nonneg _))
  refine ⟨fun i => (h i).piece F (v i), fun i => div_pos (v i).κ (Real.exp_pos _),
    fun ε e => (t.eventually (F.eventually_slight c e)).mono fun i k => k _ _ (le i) (h i), fun a p b q ε e => ?_, fun a p b q ε e => ?_, univ, dense_univ,
    fun s _ ε e => ?_⟩
  · obtain ⟨η, l, e0, e1⟩ := ((Balance.eventually_small (f := fun η => a * b - (1 - η) ^ 3 * (a * b)) (c := ε) (by simpa)).and (small one_half_pos)).exists
    have o : 0 < 1 - η := by linarith
    obtain ⟨r, r0, R, k⟩ := eventually_exponents S c (a' := a) (b' := b) (mul_pos o p) (mul_pos o q) (by nlinarith) (by nlinarith)
    filter_upwards [t.eventually k, t.eventually (F.eventually_balanced c R r0 e0)] with i k H
    obtain ⟨m, k, ⟨a0, a1⟩, ⟨b0, b1⟩, hm, hk⟩ := k _ (le i)
    have ⟨_, _, d, _, k0, _, _⟩ := v i
    refine ⟨m, k, by rwa [pairAt_snd d], by rwa [pairAt_fst d], ?_⟩
    have H := (H _ _ (le i) (h i) m k hm hk ε e).1
    rw [plain_blocks, ← F.w_eq, show k * (x i).δ * (m * (x i).δ) * (x i).κ = k * (x i).δ * (m * ((x i).δ * (u i).1.exp)) * ((x i).κ / (u i).1.exp) by field_simp] at H
    intro X
    have := 𝓢.w.nonneg X.rank_nonneg
    refine le_trans ?_ (H.trans (by unfold X; gcongr))
    grw [← a0, ← b0, sub_le_comm.1 l]; exact le_of_eq (by ring)
  · obtain ⟨η, l, e0, -⟩ := ((Balance.eventually_small (f := fun η => (b + η) * (a + η) + η * c.exp) (c := a * b + ε) (by simpa [mul_comm])).and (small e)).exists
    obtain ⟨r, -, R, k⟩ := eventually_exponents S c p q (lt_add_of_pos_right _ e0) (lt_add_of_pos_right _ e0)
    filter_upwards [t.eventually k, t.eventually (eventually_hull_le S (max R (ε⁻¹ / (-c).exp)) e0)] with i k H
    obtain ⟨m, k, ⟨a0, a1⟩, ⟨b0, b1⟩, hm, hk⟩ := k _ (le i)
    have ⟨_, _, d, _, k0, _, _⟩ := v i
    have ⟨u0, u1⟩ := MainLog.bounds (le i)
    refine ⟨m, k, by rwa [pairAt_snd d], by rwa [pairAt_fst d], plain_blocks (ℋ := ℋ) .. ▸ hull i _ (by positivity) ?_⟩
    grw [← mul_comm_div, H m k (le_max_of_le_left hm.2) (le_max_of_le_left hk.2) _ ⟨by positivity, le_max_of_le_right (by gcongr)⟩, ← l, ← a1, ← b1, ← u1]
    exact le_of_eq (by field_simp)
  · obtain ⟨C, p, k⟩ := Frames.eventually_absorbs (S := S) s c e
    refine ⟨C, fun a a0 b b0 => (t.eventually (k a a0 b b0)).mono fun i k => ?_⟩
    obtain ⟨m, k, a1, b1, H⟩ := k _ (le i)
    have ⟨_, _, d, _, k0, _, _⟩ := v i
    have := p.trans_le a0; have := p.trans_le b0
    refine ⟨m, k, by rwa [pairAt_snd d], by rwa [pairAt_fst d], ?_⟩
    have H := hull i _ (by positivity) H
    rwa [plain_add, plain_blocks, plain_eq, show (s.map _).map _ = s by simp, ← Sample.plain_add] at H

end Huge.Fits

theorem Legs.hasExactFrames [Complete E] [IsRich E] {𝓛 : Legs S j} {𝓢} (F : 𝓛.Fits 𝓢) : 𝓛.HasExactFrames 𝓢 := fun P h z p => by
  have : ∀ᶠ x in stages S, x.Valid S → ∀ u ∈ legBox 𝓛.lo 𝓛.hi, ∃ M, 𝓛.IsSeed x u M ∧ P x.δ x.r x.κ u M.toSample₂ := by
    by_contra! n
    obtain ⟨I, x, _, n⟩ : ∃ (I : Type) (x : I → Stage Ω), ((stages S).comap x).NeBot ∧ ∀ i, (x i).Valid S ∧
        ∃ u ∈ legBox 𝓛.lo 𝓛.hi, ∀ M, 𝓛.IsSeed (x i) u M → ¬P (x i).δ (x i).r (x i).κ u M.toSample₂ :=
      ⟨_, Subtype.val, comap_neBot_iff_frequently.2 (n.mono fun x h => ⟨⟨x, h⟩, rfl⟩), Subtype.prop (p := fun x : Stage Ω => x.Valid S ∧
        ∃ u ∈ legBox 𝓛.lo 𝓛.hi, ∀ M, 𝓛.IsSeed x u M → ¬P x.δ x.r x.κ u M.toSample₂)⟩
    choose v u m n using n
    choose M s _ using fun i => F.exists_isSeed (v i) (u i) countable_empty
    obtain ⟨𝒰, t⟩ := Ultrafilter.exists_le ((stages S).comap x)
    have t := tendsto_iff_comap.2 t
    have d := tendsto_δ.comp t
    have : Unbounded (𝒰 : Filter I) := ⟨_, tendsto_nat_floor_atTop.comp (tendsto_inv_nhdsGT_zero.comp d)⟩
    obtain ⟨i, h⟩ := h I 𝒰 _ _ _ _ _ (fun i => ⟨(v i).δ, (v i).r, m i⟩) (d.mono_right nhdsWithin_le_nhds) (F.bases t v (fun i => norm_le_of_legBox (m i)) s)
    exact n i _ (s i) h
  refine (frequently_bases j (eventually_valid.mp this) p).mono fun δ h => h.mono fun r h => h.mono ?_
  rintro _ ⟨x, k, rfl, rfl, rfl⟩ u m
  exact (k u m).imp fun _ => .imp_left (·.toHolds)

end RankTwoForms.Heights
