import Gln.GaussianModel.RankTwo.Heights.Frames.Cuts.ThinFrameCut
import Gln.GaussianModel.RankTwo.Heights.Frames.LatticesAtLeg
import Gln.GaussianModel.RankTwo.Heights.MarkovInequality

noncomputable section
namespace RankTwoForms.Heights
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Set ValuedField Points Cuts

variable {Ω E : Lin} [Tensor Ω] [Complete Ω] [Tensor E] {S : GenericSurface Ω} {j : SitedFieldEmbedding S.const.lin E}
  {X V : Sys (Fun E)} {N Y : E.Sub Unit} {A : (Fun E).Sub Unit} {n : ℕ} {ε η η' θ θ' : ℝ} {u : MainLog}

theorem Moderate.half {p : ℝ → ℝ → Prop} (h : Moderate p) : Moderate fun η => p (η / 2) :=
  let ⟨C, h⟩ := h
  ⟨2 * C, fun η ⟨p, q⟩ ζ z => h _ ⟨half_pos p, by linarith⟩ ζ ⟨z.1, z.2.trans (by rw [pow_mul]; gcongr; nlinarith)⟩⟩

structure Cuts.Generates (ℋ : Huge S j) (u : MainLog) (θ η : ℝ) (Y N : E.Sub Unit) (A : (Fun E).Sub Unit) : Prop where
  le : Y ≤ N
  rank : exc (Fun.const E N) A ≤ rk Y
  share {B} : ℋ.Values u A B → (1 - η) * exc (Fun.const E N) A ≤ ℋ.Q.w.shareAt θ (lat (ℋ.emb u N)) B (lat (ℋ.emb u Y))

namespace Cuts.Generates
variable {ℋ : Huge S j}

theorem self (p : 0 < θ) : Generates ℋ u θ 0 N N A := ⟨le_rfl, (excess_le_rk₂ ..).trans (by simp),
  fun b => by rw [Weight.shareAt_self .., span_lat, b.share_emb Huge.w_mem]; simp⟩

theorem mono (h : Generates ℋ u θ η Y N A) (p : 0 < θ) (l : θ ≤ θ') (e : η ≤ η') : Generates ℋ u θ' η' Y N A :=
  ⟨h.le, h.rank, fun b => le_trans (by gcongr; exact exc_nonneg ..) ((h.share b).trans (Weight.shareAt_mono _ l le_rfl (lat_mono ((ℋ.emb u).mono h.le)) _))⟩

end Cuts.Generates

variable [Complete E] [IsRich E]

namespace Legs
variable (𝓛 : Legs S j)

theorem likely_generates : ∃ C > 0, ∀ {i H H' N Y A ν θ η}, 𝓛.HasSize i H (sys (Fun.const E N) A) → Y ≤ N →
    𝓛.Sized i (ν * H' * exc (Fun.const E N) A) (Fun.const E Y) → 2 ≤ ν → 0 < θ → 0 < η → η ≤ 1 → C * (H' + H) ≤ η ^ 2 * θ / 2 →
    (1 - η / 2) * ν * exc (Fun.const E N) A ≤ rawHull (surface S j).const ν (Fun.const E Y) A → 𝓛.Likely η fun u => Generates 𝓛.toHuge u θ η Y N A := by
  classical
  obtain ⟨C, c, h⟩ := 𝓛.liouville
  refine ⟨C, c, fun {i H H' N Y A ν θ η} x l y n2 t0 e0 e1 small full => ?_⟩
  obtain ⟨n, a, r0, s⟩ := Sizes.hasSize_sys.1 x
  have n0 : 0 < ν := by positivity
  have rank : exc (Fun.const E N) A ≤ rk Y := by
    simpa using (le_mul_of_one_le_left r0.le (by nlinarith)).trans (full.trans ((Sys.raw_sys_eq_unnormalisedHull ..).ge.trans (Sys.unnormalizedHull_le_size n0.le)))
  have (u : MainLog) : ∃ B, 𝓛.Values u A B ∧ ((1 - η) * exc (Fun.const E N) A ≤ 𝓛.Q.w.shareAt θ (lat (𝓛.emb u N)) B (lat (𝓛.emb u Y)) → Generates 𝓛.toHuge u θ η Y N A) := by
    obtain ⟨B, b, -⟩ := 𝓛.exists_values u a
    by_contra! k
    exact (k B b).2 ⟨l, rank, fun b => (k _ b).1⟩
  choose B b k using this
  have le (u) := lat_mono ((𝓛.emb u).mono l)
  let f u := 𝓛.Q.w.lenHull ν (lat (𝓛.emb u Y)) (vanish (lat (𝓛.emb u N)) (fun z => 𝓛.emb u N ⊓ B u z) fun _ => θ) / θ
  have m (u) : f u ∈ Icc 0 (rawHull (surface S j).const ν (Fun.const E Y) (Fun.const E N ⊓ A)) := by
    refine ⟨div_nonneg (Weight.lenHull_nonneg ..) t0.le, le_rawHull fun K c => ?_⟩
    obtain ⟨K, -, rfl⟩ := surface_const S j ▸ c
    refine ((div_le_iff₀' t0).2 (Weight.lenHull_le_hullAt _ θ ν (le u) _)).trans ((Weight.hullAt_le_hull ..).trans ((Weight.hull_le _ _ _ _ (𝓛.emb u K)).trans ?_))
    rw [((Huge.Values.const N).inf (b u)).share_emb Huge.w_mem]; simp
  refine (Likely.of_mean (t := η / 2 * ν * exc (Fun.const E N) A) (fun u => sub_nonneg.2 (m u).2) (by positivity) (fun mean u =>
    (h mean u _ i _ _ N Y _ ν θ _ n l inf_le_left s y n0.le t0 fun u => (Huge.Values.const N).inf (b u)).trans ((div_le_iff₀ t0).2 (by
      linear_combination ν * exc (Fun.const E N) A * small))) ((Bdd.const _).sub (.of_mem m))).mono fun u h => k u (le_of_mul_le_mul_left ?_ n0)
  have : f u ≤ ν * 𝓛.Q.w.shareAt θ (lat (𝓛.emb u N)) (B u) (lat (𝓛.emb u Y)) := by
    rw [Weight.shareAt, ← mul_div_assoc, ← Weight.lenShare_vanish_inf (M := lat (𝓛.emb u N)) _ ((le u).trans inf_le_left) inf_le_left]
    exact div_le_div_of_nonneg_right (Weight.lenHull_le_mul ..) t0.le
  linarith [show rawHull (surface S j).const ν (Fun.const E Y) A ≤ rawHull (surface S j).const ν (Fun.const E Y) (Fun.const E N ⊓ A) by gcongr; exact inf_le_right]

def Cuttable (ε η θ : ℝ) (n : ℕ) (X V : Sys (Fun E)) : Prop := ∀ ⦃U T N A B g⦄, Blade X V U T N A B g → ∃ J ≤ N, (∀ W, On W N → On W (A ⊔ B) → On W J) ∧
  exc (Fun.const E J) (A ⊔ B) ≤ ε * (X.rank * V.rank) ∧ 𝓛.Likely η fun u => Generates 𝓛.toHuge u θ η (cut g J (.range n) N) N A

variable {𝓛} in
theorem Cuttable.mono (h : 𝓛.Cuttable ε η θ n X V) (p : 0 < θ) (l : θ ≤ θ') (e : η ≤ η') : 𝓛.Cuttable ε η' θ' n X V := fun _ _ _ _ _ _ b =>
  let ⟨J, i, o, s, k⟩ := h b; ⟨J, i, o, s, (k.of_le e).mono fun _ h => h.mono p l e⟩

variable {𝓛} in
theorem Cuttable.of_le {ε'} (h : 𝓛.Cuttable ε η θ n X V) (l : ε ≤ ε') : 𝓛.Cuttable ε' η θ n X V := fun _ _ _ _ _ _ b =>
  let ⟨J, i, o, s, k⟩ := h b; ⟨J, i, o, s.trans (mul_le_mul_of_nonneg_right l (mul_nonneg X.rank_nonneg V.rank_nonneg)), k⟩

theorem cuttable_zero (p : 0 < θ) (e : 0 ≤ ε) (q : 0 ≤ η) : 𝓛.Cuttable ε η θ 0 X V := fun _ _ _ _ _ _ _ =>
  ⟨⊥, bot_le, fun _ _ _ => Class.bot _, by simpa [exc] using mul_nonneg e (mul_nonneg X.rank_nonneg V.rank_nonneg),
    .of_forall fun _ _ => by simpa [cut] using (Generates.self p).mono p le_rfl q⟩

theorem cuttable_thin : Moderate fun η ζ => ∀ H > 0, ∀ τ > 0, ∀ D ≥ H / ζ, ∀ ε > 0, ∀ᶠ z in 𝓝[>] 0, ∀ y > 0, ∀ i, ∀ a ∈ Icc (η * H) H, ∀ X V,
    𝓛.Thin i ζ (ζ * H) y (along i a τ) X → Under S j z (fun k => (1 + ζ) * along i a τ k) X → IsBlock i z D V →
    ∀ᶠ p in 𝓛.late y z z, ∀ n : ℕ, n * (prod S j V).rank * D ≤ (1 - η) * a → 𝓛.Cuttable ε η (η * H) n (p.1 * X) (prod S j V) := by
  obtain ⟨C, c0, lik⟩ := 𝓛.likely_generates
  obtain ⟨M, m1, size⟩ := 𝓛.exists_hasSize_prod {1}
  refine ((moderate_le (114 * C) 4).and (moderate_le 34 2)).mono fun η ζ e0 e1 z0 _ ⟨z4, z2⟩ H h0 τ t0 D hD ε ε0 => ?_
  have d0 := (div_pos h0 z0).trans_le hD
  filter_upwards [eventually_cutsFlat S j z0 (by nlinarith) t0 (mul_pos e0 h0) d0 ε0, small (mul_pos z0 h0), small (ε := ζ * H / M), small (ε := √(η * (η * H) * τ / 2))]
    with z flat ⟨q, zH⟩ ⟨_, zM⟩ ⟨_, zτ⟩ y y0 i a ⟨lo, hi⟩ X V x u v
  obtain ⟨t, flat⟩ := flat y y0 i a ⟨lo, hi.trans ((div_le_iff₀' z0).1 hD)⟩ X V u (by simpa using x.full) v.toPlain
  filter_upwards [𝓛.eventually_isBaseAt t, 𝓛.eventually_hasSize] with ⟨O, κ⟩ base s n w U T N A B g b
  have k0 : 0 < κ := base.pos
  have a0 := (mul_pos e0 h0).trans_le lo
  replace size (k) := size k V (by simpa using v.main)
  obtain ⟨H', along⟩ := x.along
  have sx := ((s _).mul x.across).mono (H' := 2 * (ζ * H)) (by linarith)
  have sv : ∀ k, 𝓛.HasSize k (Heights.along i _ (3 * (ζ * H)) k) (O * X * prod S j V) := (forall_along i).2
    ⟨(((s i).mul along).mul (size i)).mono (along_self ..).ge, (sx.mul (size _)).mono (by grw [along_rev, v.across, (le_div_iff₀' (by positivity)).1 zM]; linarith)⟩
  have r : exc (Fun.const E N) A = (O * X).rank := by rw [← b.left, Sys.rank_sys]
  have r' : exc (Fun.const E N) (A ⊔ B) = (O * X).rank * (prod S j V).rank := by rw [← Sys.rank_mul, ← b.mul, Sys.rank_sys]
  obtain ⟨Λ, l, J, le, m, o, cost⟩ := Sizes.exists_minimiser (Λ := 2 * D * τ * κ) (Sizes.hasSize_sys.1 (b.mul ▸ sv i)).1
    (fun k => (Sizes.hasSize_sys.1 (b.mul ▸ sv k)).2.2.2) (by positivity)
  obtain ⟨share, flat⟩ := flat O κ base b Λ l J m (o _ (On.inl b.source) (Class.sup _ (On.inl b.kernel) (On.inr b.blade)))
  have r0 := sx.over.pos
  have left : η * a ≤ a - n * (prod S j V).rank * D + 4 * ζ * a := by linarith [mul_pos z0 a0]
  have := (mul_pos e0 a0).trans_le left
  refine ⟨J, le, o, share, lik (H' := 54 * (ζ * H) / η) (b.left ▸ sx) cut_le ?_ ?_ (by positivity) e0 (by linarith) ?_
    (le_trans ?_ (flat n (by linarith [mul_pos e0 a0])))⟩
  · rw [SitedFieldEmbedding.map_cut, cut_eq]
    refine ((Sizes.Sized.finsetInf fun k _ => (cost i.rev).perm (g k)).neutral_inf (Sizes.hasSize_sys.1 (b.mul ▸ sv i)).1).mono ?_
    grw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, along_rev, r, r', ← left]
    field_simp
    linarith [mul_pos e0 a0]
  · grw [← left, ← lo]
    linear_combination 2 * base.one_le + 2 * κ * (Real.le_sqrt' q).1 zτ
  · field_simp
    nlinarith [mul_pos c0 z0]
  · rw [r]
    linear_combination τ * κ * (O * X).rank * (η / 2 * left + a / 2 * z2)

theorem cuttable_plain : Moderate fun η ζ => ∀ H, ∀ τ ∈ Ioc 0 (η * H), ∀ r ≥ ζ⁻¹, ∀ D ≥ H / ζ, ∀ ε > 0, ∀ᶠ z in 𝓝[>] 0, ∀ y > 0, ∀ᶠ δ in 𝓝[>] 0, ∀ i,
    ∀ a ∈ Icc (η * H) H, ∀ s V, Plain (ζ * τ) δ (along i a τ) s → HasSeed r τ s → (s.map (·.sizeIn i.rev)).sum ≤ ζ * H → IsBlock i δ D V →
    ∀ᶠ p in 𝓛.late y z z, ∀ n : ℕ, n * (prod S j V).rank * D ≤ (1 - η) * a → 𝓛.Cuttable ε η (η * H) n (p.1 * prod S j s) (prod S j V) := by
  obtain ⟨M, m1, size⟩ := 𝓛.exists_hasSize_prod {1}
  refine (𝓛.cuttable_thin.trans ((plainFlat S j).seeded.and (moderate_le M 1))).mono fun η ζ e0 _ z0 _ ⟨ξ, l, _, cut, flat, m⟩ H τ ⟨t0, t1⟩ r hr D hD ε ε0 => ?_
  have h0 := pos_of_mul_pos_right (t0.trans_le t1) e0.le
  filter_upwards [cut H h0 τ t0 D (le_trans (by gcongr) hD) ε ε0, self_mem_nhdsWithin] with z cut p y y0
  filter_upwards [flat H τ t0 r hr y y0, small p] with δ flat ⟨d0, d⟩ i a u s V h seed across v
  replace size (k) := size k s (by simpa using h.main)
  have mem : ∀ k, along i a τ k ∈ Icc τ H := by simp [forall_along i, t1.trans u.1, u.2, t1.trans (u.1.trans u.2), -Fin.forall_fin_two]
  have le (k) : along i a τ k + ζ * τ ≤ (1 + ξ) * along i a τ k := by nlinarith [(mem k).1]
  exact cut y y0 i a u _ V ⟨h.degrees.mono le, ⟨_, size i⟩, (size _).mono (by grw [across]; nlinarith), flat _ s mem h seed⟩ ((Under.of_plain h d0.le).mono d le)
    ⟨v.mono d d, v.across.trans d⟩

theorem cuttable_mul_prod (b : 𝓛.HasBases) : Moderate fun η ζ => ∀ H, ∀ σ ∈ Ioc 0 H, ∀ D ≥ H / ζ, ∀ ε > 0, ∀ᶠ δ in 𝓝[>] 0, ∀ i, ∀ a ∈ Icc (η * H) H, ∀ s V,
    Plain (ζ * σ) δ (Pi.single i a) s → (s.map (·.sizeIn i.rev)).sum ≤ ζ * σ → IsBlock i δ D V → ∃ T, Under S j ε (fun _ => η * σ / 4) T ∧
      ∀ n : ℕ, n * (prod S j V).rank * D ≤ (1 - η) * a → 𝓛.Cuttable ε η (η * H) n (T * prod S j s) (prod S j V) := by
  refine (𝓛.cuttable_plain.half.slack 200 3).mono fun η ζ e0 e1 z0 _ ⟨ξ, x0, zx, xe, z3, cut⟩ H σ ⟨s0, sH⟩ D hD ε ε0 => ?_
  have h0 := s0.trans_le sH
  obtain ⟨τ, t0, eτ⟩ : ∃ τ > 0, τ = ξ ^ 2 * σ / 100 := ⟨_, by positivity, rfl⟩
  have tσ : τ ≤ η * σ / 200 := by linear_combination eτ + ξ * σ / 100 * (xe.trans e1) + σ / 200 * xe
  have r1 : 1 ≤ (8 / ξ) ^ 2 := one_le_pow₀ ((one_le_div x0).2 (by linarith))
  have log : 1 + Real.log ((8 / ξ) ^ 2) ≤ 16 / ξ := by
    rw [Real.log_pow]; linear_combination (norm := (push_cast; ring_nf; norm_num)) 2 * Real.log_le_sub_one_of_pos (x := 8 / ξ) (by positivity)
  obtain ⟨z, cut, p, q⟩ := ((cut (2 * H) τ ⟨t0, by nlinarith [mul_pos e0 h0]⟩ ((8 / ξ) ^ 2) (by field_simp; linarith) D
    (le_trans (by field_simp; nlinarith [mul_pos x0 x0]) hD) ε ε0).and (small (half_pos ε0))).exists
  obtain ⟨y, y0, _⟩ := b z p z p
  filter_upwards [cut y y0, small (half_pos ε0)] with δ cut ⟨d0, d⟩ i a m s V h across v
  obtain ⟨k, l, k0⟩ := (((tendsto_const_div_atTop_nhds_zero_nat τ).eventually_le_const d0).and (eventually_gt_atTop 0)).exists
  have e : k * (τ / k) = τ := by field_simp
  have seed := (plain_blocks (δ := τ / k) (by positivity) r1 k k).mono (ζ' := ξ * τ / 2) (by grw [log]; exact le_of_eq (by field_simp; ring)) l
  rw [e] at seed
  have tt : ξ * τ ≤ τ / 2 := by nlinarith
  have total := seed.total_le (Real.log_nonneg r1) fun m u => (skew_blocks (by positivity) r1 m u).le
  simp only [Matrix.cons_val] at total
  obtain ⟨O, cut, base⟩ := ((cut i (a + τ) ⟨by linarith [m.1], by nlinarith [m.2]⟩ _ V ((seed.add h).near fun k => by
    have : ξ * τ / 2 + ζ * σ ≤ ξ * τ := by rw [eτ]; nlinarith
    fin_cases i <;> fin_cases k <;> simpa [along, add_comm τ]) ⟨_, by positivity, k, e.ge, le_self_add⟩ (by
    grw [Multiset.map_add, Multiset.sum_add, across, Multiset.sum_map_le_sum_map _ Member.size fun m _ => by
      unfold Member.sizeIn Member.size; have := m.skew_nonneg; gcongr; fin_cases i <;> simp [(m.pos _).le], ← Member.total, total, log, tt, zx, ← sH, eτ]
    field_simp; norm_num) v).and (𝓛.eventually_isBaseAt ∅)).exists
  refine ⟨_, ((Under.of_degrees ⟨base.over, base.tilt⟩).mul (.of_plain seed d0.le)).mono (by linarith) fun k => ?_, fun n w => ?_⟩
  · fin_cases k <;> simp <;> linarith
  rw [mul_assoc, ← prod_add]
  exact (cut n (by nlinarith [m.1, mul_pos e0 h0])).mono (by positivity) (by linarith) (by linarith)

end Legs
end RankTwoForms.Heights
