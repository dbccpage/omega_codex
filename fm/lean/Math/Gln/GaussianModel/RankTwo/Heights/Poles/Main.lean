import Gln.GaussianModel.RankTwo.Heights.Poles.ThinFramePartialFractions
import Gln.GaussianModel.RankTwo.Heights.Poles.SubspacePresentation

namespace RankTwoForms.Heights.Poles
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Set Real

theorem split_across {ζ δ a s} (h : Plain ζ δ a s) (i) : ∃ t t', s = t + t' ∧ Plain (2 * ζ) δ (along i (a i) 0) t ∧
    Plain (2 * ζ) δ (along i 0 (a i.rev)) t' ∧ (t.map (·.sizeIn i.rev)).sum ≤ ζ := by
  obtain ⟨t, t', rfl, p, p'⟩ : ∃ t t', s = t + t' ∧ (∀ m ∈ t, m.scale i.rev ≤ m.scale i) ∧ ∀ m ∈ t', m.scale i ≤ m.scale i.rev :=
    ⟨_, _, (Multiset.filter_add_not (fun m : Member => m.scale i.rev ≤ m.scale i) s).symm, by simp, by simp +contextual [le_of_lt]⟩
  have key (t : Multiset Member) (i : Fin 2) (p : ∀ m ∈ t, m.scale i ≤ m.scale i.rev) : (t.map (·.scale i)).sum ∈ Icc 0 (t.map (·.sizeIn i)).sum ∧
      (t.map (·.sizeIn i)).sum ≤ (t.map fun m => min (m.sizeIn 0) (m.sizeIn 1)).sum :=
    ⟨⟨Multiset.sum_nonneg (by simp [(Member.pos ..).le]), Multiset.sum_map_le_sum_map _ _ fun m _ => m.scale_le_sizeIn i⟩,
      Multiset.sum_map_le_sum_map _ _ fun m x =>
        have : ∀ k, m.sizeIn i ≤ m.sizeIn k := (forall_fin i).2 ⟨le_rfl, mul_le_mul_of_nonneg_right (p m x) (by linarith [m.skew_nonneg])⟩
        le_min (this 0) (this 1)⟩
  have ⟨⟨_, _⟩, _⟩ := key t i.rev (by simpa); have ⟨⟨_, _⟩, _⟩ := key t' i p'
  have k := h.skew; have d := (forall_fin i).1 h.degree
  simp only [Multiset.map_add, Multiset.sum_add, abs_le] at k d
  refine ⟨t, t', rfl, h.part (by linarith) ((forall_fin i).2 ?_), (add_comm t t' ▸ h).part (by linarith) ((forall_fin i).2 ?_), by linarith⟩ <;>
    simp only [along_self, along_rev, abs_le] <;> and_intros <;> linarith

theorem chain {p q} (h : Moderate p) (c : ℝ) (n : ℕ) (k : Moderate q) :
    Moderate fun η ξ => ∃ ε w, ξ ≤ w ∧ w ≤ ε ∧ c * ε ≤ η ^ n ∧ p ε w ∧ q w ξ :=
  (h.trans k).step c n fun _ ε _ _ _ _ _ l _ _ ⟨w, a, b, h⟩ => ⟨ε, w, a, b, l, h⟩

variable {Ω E : Lin} [Tensor Ω] [Complete Ω] [Tensor E] [Complete E] [IsRich E] {S : GenericSurface Ω} {j : SitedFieldEmbedding S.const.lin E} {𝓛 : Legs S j}

theorem good {B F M X Z : Sys (Fun E)} {n : ℕ} {κ u v α σ b R H ε η θ : ℝ} (cheap : HasLinearRelationBound 𝓛.toSizes F n B) (f₀ : Flat S j M κ (u * v) R (ε * R))
    (f₁ : Flat S j (M * F) κ ((u + α) * v) R (ε * R)) (f₂ : Flat S j (F ^ n * M) κ ((u + n * α) * v) R (ε * R)) (m : ∀ i, 𝓛.HasSize i H M)
    (f : ∀ i, 𝓛.HasSize i H F) (x : X.Over (surface S j).const (surface S j).field) (z : Z.Over (surface S j).const (surface S j).field) (e : X * Z = B * M)
    (bal : 𝓛.Likely ε fun l => ∀ Y, 𝓛.Reduces l X Y → Y.BalancedAt 𝓛.Q.w θ ε ((u + n * α - σ) * (v - σ) * κ)) (k : 0 < κ) (a0 : 0 < α) (s : σ ∈ Ioc 0 ε)
    (e1 : ε ≤ 1) (t : θ ∈ Ioc 0 η) (b1 : 1 ≤ b) (nb : n ≤ 2 * b) (hu : u + α ≤ 3 * b) (ha : u + n * α ∈ Icc 1 (2 * b ^ 2)) (hv : v ∈ Icc 1 (2 * b))
    (big : 24 * b ^ 3 ≤ R) (small : 14 * R ^ 3 * ε ≤ η) : Good 𝓛 (B * M) (F ^ n * M) κ ((u + n * α) * v) (648 * b ^ 3 * H) η ε := by
  have b2 : b ≤ b ^ 2 := by nlinarith
  have b3 : b ^ 2 ≤ b ^ 3 := by nlinarith
  have R1 : 1 ≤ R := by linarith
  have R3 : R ≤ R ^ 3 := le_self_pow₀ R1 (by simp)
  have e0 := s.1.trans_le s.2; have := ha.1; have := hv.1; have := (m 0).nonneg; have := t.1
  have hi : (u + n * α) * v ≤ R / 2 := by grw [ha.2, hv.2]; linarith
  have lo := one_le_mul_of_one_le_of_one_le ha.1 hv.1
  obtain ⟨c, c1, d, d1, h⟩ := cheap (ν := 6 * b ^ 2) f₀ (add_mul u α v ▸ f₁) m f k (by positivity) (by positivity) (by grw [← add_mul, hu, hv.2]; linarith)
    (by linarith) (by linarith)
  refine ⟨k, lo, by grw [hi, ← small, ← R3]; linear_combination 8 * R * e0,
    (f₂ _ (by linarith) (by linarith)).2.trans (by grw [← small, ← R3]; linear_combination 13 * R * κ * e0),
    ⟨R, by linarith, c, by grw [c1, nb]; linarith, d, ?_, h⟩, bal.mono fun l h => ?_⟩
  · have : n ≤ R := by linarith
    linear_combination d1 + κ / 2 * small + 7 * R ^ 2 * ε * κ * this
  obtain ⟨_, -, -, x⟩ := 𝓛.exists_holds l x countable_empty
  obtain ⟨_, -, -, z⟩ := 𝓛.exists_holds l z countable_empty
  have : 0 ≤ u + n * α - σ := by linarith [s.2]
  have : 0 ≤ v - σ := by linarith [s.2]
  refine ⟨_, e ▸ x.mul z, ((z.isLattice.balancedAt (h _ x)).raise (τ := 2 * ε) ?_).mono t.2 (by linarith)⟩
  have := s.1
  linear_combination κ * (2 * (u + n * α) * v * s.2 + σ * (v * ha.1 + (u + n * α) * hv.1 + s.1))

set_option maxHeartbeats 800000 in
theorem exists_good (flat : PlainFlat S j) (hb : 𝓛.HasBases) (frames : 𝓛.HasFrames) {C₀ : ℝ} (C0 : 0 < C₀) : ∃ C ≥ 1, Moderate fun η ξ =>
    ∀ b ∈ Icc 1 η⁻¹, ∀ (a : Fin 2 → ℝ) (k : Fin 2), a k ∈ Icc 1 (b ^ 2) → a k.rev ∈ Icc 1 b → ∀ P ≥ 4 * C * (1 + 10 * log ξ⁻¹),
    ∀ᶠ z in 𝓝[>] 0, ∀ y > 0, ∀ᶠ δ in 𝓝[>] 0, ∀ δ' ∈ Ioc 0 δ, ∃ f s D B H, ∃ ε > 0, Plain η δ' a (f + s) ∧ (∀ m ∈ f + s, m.skew ≤ 10 * log ξ⁻¹) ∧
      Degrees S j (fun _ => η) D ∧ (∀ i, 𝓛.HasSize i (3 * P * b ^ 2) (D * prod S j f * prod S j s)) ∧ 𝓛.HasSize k.rev H (D * prod S j f) ∧ C₀ * H ≤ ε ^ 3 ∧
      Fractions.Gen (𝓛.neutral.image (Fun.const E)) B (D * prod S j f) ∧ ∀ c t Z h, (∀ i, c i ∈ Icc 0 b) → Plain ξ δ c t → Degrees S j (fun _ => ξ) Z →
        (∀ i, 𝓛.HasSize i h (Z * prod S j t)) → ∀ᶠ p in 𝓛.late y z z, let M := prod S j s * (p.1 * (Z * prod S j t))
          Good 𝓛 (B * M) (D * prod S j f * M) p.2 ((a k + c k) * (a k.rev + c k.rev)) (648 * b ^ 3 * (P * (b + h))) η ε := by
  obtain ⟨C, C1 : 1 ≤ C, sized⟩ := 𝓛.exists_hasSize_prod {1}
  simp only [Finset.mem_singleton] at sized
  have pole : Moderate fun w ξ => PoleAt 𝓛.toSizes (w ^ 5) (10 * log ξ⁻¹) := let ⟨K, h⟩ := exists_pole flat hb
    ⟨5 * K, fun w ⟨p, l⟩ => pow_mul w 5 K ▸ h _ ⟨by positivity, by grw [l]; norm_num⟩⟩
  refine ⟨C, C1, (chain ((flatAt 𝓛.toSizes flat).and frames.thin) (14 * 24 ^ 3) 10
    (chain (flatAt 𝓛.toSizes flat) (69 * C * (1 + C₀)) 4 (pole.and (moderate_le 2 5)))).mono ?_⟩
  rintro η ξ η0 η1 ξ0 ξ1 ⟨ε, w, ξw, wε, small, ⟨fl, thin⟩, e, v, ξv, ve, tiny, fl', pole, ξ5⟩ b ⟨b1, bη⟩ a k ⟨a1, a2⟩ ⟨a3, a4⟩ P hP
  have w0 := ξ0.trans_le ξw; have v0 := ξ0.trans_le ξv; have ε0 := w0.trans_le wε; have e0 := v0.trans_le ve
  have L0 := log_nonneg ((one_le_inv₀ ξ0).2 (by linarith only [ξ1, η1]))
  obtain ⟨R, big, small⟩ : ∃ R, 24 * b ^ 3 ≤ R ∧ 14 * R ^ 3 * ε ≤ η := ⟨24 * η⁻¹ ^ 3, by gcongr, by field_simp; linarith only [small]⟩
  have b2 : b ≤ b ^ 2 := le_self_pow₀ b1 (by simp)
  have bR : 24 * b ^ 2 ≤ R := big.trans' (by gcongr; simp)
  have R1 : 24 ≤ R := by linarith only [bR, b2, b1]
  have εR : 8000 * (ε * R) ≤ η := by grw [← small, pow_succ R]; nth_grw 2 [← R1]; linear_combination 64 * R * ε0
  have wη : 1000 * w ≤ η := by grw [← εR, ← R1]; linarith only [wε, ε0]
  have w1 : w ≤ 1 / 100 := by linarith only [wη, η1]
  have ⟨p2, w2⟩ := step w0 w1 1 2; have ⟨p3, w3⟩ := step w0 w1 2 3; have ⟨p4, w4⟩ := step w0 w1 3 4
  have w7 : w ^ 7 ≤ w ^ 4 := pow_le_pow_of_le_one w0.le (w1.trans (by norm_num)) (by simp)
  have vw : v ≤ w ^ 4 := by grw [← tiny, ← C1, ← C0]; linarith only [ve, e0]
  have v1 : v ≤ 1 / 100 := by linarith only [vw, w4, w3, w2, w1]
  have v5 : v ^ 5 ≤ v / 100 := by simpa using (step v0 v1 1 5).2
  obtain ⟨n, bn, nb⟩ : ∃ n : ℕ, b ≤ n ∧ n ≤ 2 * b := ⟨_, Nat.le_ceil b, Nat.ceil_le_two_mul (by linarith only [b1])⟩
  have n1 := b1.trans bn
  have nw : n * w ≤ 1 / 2 := by grw [show n ≤ R by linarith only [nb, bR, b2, b1], wε]; linarith only [εR, η1]
  have nv : n * v ^ 5 ≤ w ^ 3 / 100 := by grw [v5, vw]; linear_combination w ^ 3 / 100 * nw + p3 / 200
  obtain ⟨α, eα⟩ : ∃ α, n * α = a k - w ^ 2 := ⟨_, mul_div_cancel₀ _ (by positivity)⟩
  have half : 1 / 2 ≤ n * α := by linarith only [eα, a1, w2, w1]
  have wα : w ≤ α := le_of_mul_le_mul_left (nw.trans half) (by positivity)
  have αb : α ≤ b := le_of_mul_le_mul_left (a := (n : ℝ)) (by linear_combination eα + a2 + b * bn + p2) (by positivity)
  have bw : b ≤ w⁻¹ := by grw [bn]; field_simp; linarith only [nw]
  have vw' : v ≤ w := by linarith only [vw, w4, w3, w2, w0]
  filter_upwards [thin R (by positivity) (w⁻¹ ^ 10) (le_self_pow₀ (b1.trans bw) (by simp)) (w ^ 2) p2
    (by grw [log_pow, log_le_self (by positivity), ← R1]; field_simp; norm_num) (v ^ 2) (by positivity), Ioc_mem_nhdsGT p3] with z thin ⟨_, zw⟩ y y0
  obtain ⟨d, thin, d0⟩ := ((thin y y0).and self_mem_nhdsWithin).exists
  filter_upwards [fl k R z zw y y0, Ioc_mem_nhdsGT d0, exists_thin (ζ := w) (H := R) hb fl' pole v0 ve v1 n1 (by grw [vw', nw]; norm_num)
    ⟨vw'.trans wα, by grw [αb, bw, vw']⟩ d0 k sized C1 (le_of_mul_le_mul_right (a := w)
      (by grw [← C0] at tiny; linear_combination 69 * C * e * nw + tiny + w4 + w3 / 100 + 69 / 2 * C * e0 + 9999 / 10000 * p2) w0) half (by linarith only [R1])]
    with δ fl ⟨_, δd⟩ poles δ' m
  obtain ⟨T, f, B, D, h, deg, full⟩ := poles δ' m
  obtain ⟨N, ⟨p₀, seed, k₀⟩, p₁, k₁⟩ := ((eventually_seed w0 w1 m.1).and (eventually_bar (a := a k.rev - w ^ 2) k.rev w0 w1
    (by linarith only [a3, w2, w1]) (by linarith only [a4, bw, p2]) m.1)).exists
  generalize bar 0 _ _ N + bar 1 _ _ N = s₀ at p₀ seed k₀
  generalize bar k.rev _ _ N = s₁ at p₁ k₁
  rw [show along k.rev (a k.rev - w ^ 2) 0 = along k 0 (a k.rev - w ^ 2) by ext i; fin_cases k <;> fin_cases i <;> rfl] at p₁
  have ps : Plain (w ^ 3 / 100) δ' (along k (w ^ 2) (a k.rev)) (s₀ + s₁) := (p₀.add p₁).near ((forall_fin k).2 (by simp; linarith only [w7, w4, p4]))
  have pf : Plain (w ^ 3 / 100) δ' (along k (n * α) 0) (n • f) := (h.plain.nsmul n).near ((forall_fin k).2 (by simpa))
  have size {a s} (p : Plain (w ^ 3 / 100) δ' a s) (l : ∀ m ∈ s, m.skew ≤ 10 * log ξ⁻¹) (h : a k ≤ b ∧ a k.rev ≤ b) (i) : 𝓛.HasSize i (P * b - 1) (prod S j s) :=
    (sized i s p.main).mono <| by
      have : 1 ≤ C * b * (1 + 10 * log ξ⁻¹) := by grw [← L0, ← C1, ← b1]; simp
      grw [sum_sizeIn_le l, p.sum_le, (forall_fin k (p := (a · ≤ b))).2 h i, hP, show w ^ 3 / 100 ≤ b by linarith only [w3, w2, w1, b1]]
      linarith only [this]
  have skew : ∀ m ∈ s₀ + s₁, m.skew ≤ 10 * log ξ⁻¹ := fun x h => ((Multiset.mem_add.1 h).elim (k₀ x) (k₁ x)).trans (by gcongr)
  have one : v ^ 5 ≤ w ^ 3 / 100 := nv.trans' (le_mul_of_one_le_left (by positivity) n1)
  have sF (i) : 𝓛.HasSize i (P * b) (T * prod S j f) := ((h.size i).mul (size (h.plain.mono one) h.skew
    (by simp only [along_self, along_rev]; exact ⟨αb, by positivity⟩) i)).mono (by linarith only [v5, v1])
  have sS := size ps skew (by simp only [along_self, along_rev]; exact ⟨by linarith only [w2, w1, b1], a4⟩)
  have pow : T ^ n * prod S j (n • f) = (T * prod S j f) ^ n := by rw [prod_nsmul, mul_pow]
  have P1 : 1 ≤ P := by grw [hP, ← L0, ← C1]; norm_num
  refine ⟨n • f, s₀ + s₁, T ^ n, B, _, ε, ε0, (pf.add ps).near ((forall_fin k).2 (by simp [eα]; linarith only [w3, w2, wη, w0])),
    fun x m => (Multiset.mem_add.1 m).elim (fun m => h.skew x (Multiset.mem_of_mem_nsmul m)) (skew x),
    (h.degrees_pow n1).mono fun _ => min_le_of_left_le (by linarith only [v5, vw', wη, w0]),
    fun i => pow ▸ (((sF i).pow n).mul (sS i)).mono (by linear_combination P * b * nb + P * b2),
    pow ▸ ((h.size _).mul (sized _ _ h.plain.main)).pow n, ?_, pow ▸ h.gen, fun c t Z H mem pt dZ sZ => ?_⟩
  · grw [h.across, ← wε, ← show w ^ 4 ≤ w ^ 3 by linarith only [w4, p3], ← tiny, ← ve]
    have : n * v ^ 5 ≤ v := by grw [pow_succ', pow_le_of_le_one v0.le (v1.trans (by norm_num)) four_ne_zero]; linear_combination v * ((n : ℝ) * vw' + nw) + v0 / 2
    linear_combination C₀ * (1 + C) * this + C₀ * v * C1 + (69 + 67 * C₀) * C * v0
  obtain ⟨⟨c1, c2⟩, c3, c4⟩ := (forall_fin k).1 mem
  obtain ⟨t₀, t₁, rfl, q₀, q₁, across⟩ := split_across pt k
  obtain ⟨th, under⟩ := full (c k) ⟨c1, by linarith only [c2, b2, bR, b1]⟩ t₀ (q₀.mono ξ5) (by linarith only [across, ξ5, ξ0])
  have pM : Plain (w ^ 3 / 2) δ (along k (w ^ 2 + c k) (a k.rev + c k.rev)) (s₀ + s₁ + (t₀ + t₁)) :=
    ((ps.mono le_rfl m.2).add pt).near ((forall_fin k).2 (by simp; linarith only [ξ5, one, p3]))
  have flat {l : ℕ} (o : (l : ℝ) ≤ n) : ∀ᶠ p in 𝓛.late y z z, Flat S j ((T * prod S j f) ^ l * (prod S j (s₀ + s₁) * (p.1 * (Z * prod S j (t₀ + t₁))))) p.2
      ((w ^ 2 + c k + l * α) * (a k.rev + c k.rev)) R (ε * R) := by
    have α0 := w0.trans_le wα
    have ⟨x, x'⟩ : l * α ∈ Icc 0 (n * α) := ⟨by positivity, by gcongr⟩
    have lv : l * v ^ 5 ≤ w ^ 3 / 100 := by grw [o, nv]
    refine (fl (w ^ 2 + c k + l * α) (a k.rev + c k.rev) (by and_intros <;> linarith only [x, x', eα, a2, a3, a4, c1, c2, c3, c4, b2, bR, w2, w1])
      ((pM.add ((h.plain.mono le_rfl m.2).nsmul l)).near ((forall_fin k).2 (by simp; linarith only [lv, p3]))) (hasSeed_add (hasSeed_add (hasSeed_add seed _) _) _)
      ((dZ.mul ((h.degrees.mono fun _ => (div_le_self (le_min (by positivity) m.1.le) n1).trans (min_le_left ..)).pow l)).mono
        fun _ => by linarith only [lv, p3, ξ5, one])).mono fun p h => ?_
    convert h R using 1
    simp only [prod_add, prod_nsmul, mul_pow]; ac_rfl
  have dX := (gen_degrees h.gen ((h.degrees.mul h.plain.degrees).pow n)).mul q₀.degrees
  filter_upwards [flat (l := 0) (by simp), flat (l := 1) (by simpa using n1), flat le_rfl, 𝓛.eventually_isBaseAt ∅, 𝓛.eventually_hasSize,
    thin k (n * α + c k) (by constructor <;> linarith only [εR, η1, half, eα, p2, a2, c1, c2, b2, bR]) (a k.rev + c k.rev - w ^ 2)
      (by constructor <;> linarith only [εR, η1, p2, w2, w1, a3, a4, c3, c4, b2, bR]) _ _ (s₁ + t₁) s₀ th under ⟨_, dX⟩
      (deg.mono fun _ => by linarith only [vw, w4, p3]) ((((p₁.mono le_rfl m.2).add q₁).mono le_rfl δd).near
        fun i => by fin_cases k <;> fin_cases i <;> simp [along, Fin.rev, sub_add_eq_add_sub] <;> linarith only [w7, w4, p3, ξ5, one]) seed
      (p₀.mono le_rfl (m.2.trans δd)).scale_le] with p f₀ f₁ f₂ base sO bal
  have H0 := (sZ 0).nonneg
  rw [pow, show a k + c k = w ^ 2 + c k + n * α by linarith only [eα]]
  rw [show n * α + c k = w ^ 2 + c k + n * α - w ^ 2 by ring] at bal
  exact good h.hasLinearRelationBound₂ (by simpa using f₀) (by rwa [pow_one, mul_comm (T * _), Nat.cast_one, one_mul] at f₁) f₂
    (fun i => ((sS i).mul ((sO i).mul (sZ i))).mono (by linear_combination H * P1 + zw + w3 + w2 / 100 + w1 / 10000))
    (fun i => (sF i).mono (by linear_combination P * H0)) (base.over.mul (dX.over.mul (over_prod S j _))) dZ.over (by simp only [prod_add]; ac_rfl) bal base.pos
    (w0.trans_le wα) ⟨p2, by linarith only [w2, wε, w0]⟩ (by grw [← R1] at εR; linarith only [εR, η1]) ⟨by positivity, by linarith only [εR, η0]⟩ b1 nb
    (by linarith only [w2, w1, b1, c2, αb]) (by constructor <;> linarith only [eα, a1, a2, c1, c2, b2]) (by constructor <;> linarith only [a3, a4, c3, c4]) big small

theorem _root_.RankTwoForms.Heights.Legs.hasPoles (flat : PlainFlat S j) (hb : 𝓛.HasBases) (frames : 𝓛.HasFrames) : 𝓛.HasPoles := by
  obtain ⟨C₀, C0, present⟩ := exists_presents 𝓛
  obtain ⟨C, C1 : 1 ≤ C, K, main⟩ := exists_good flat hb frames C0
  obtain ⟨M, big⟩ := exists_nat_ge (648 * (4 * C * (2 + 10 * K)))
  refine ⟨M, fun η m b mb a k a1 a2 => ?_⟩
  have η0 := m.1
  have half : 1 / 2 ≤ log η⁻¹ := by rw [log_inv]; linarith [log_le_sub_one_of_pos η0, m.2]
  have KM : 10 * K ≤ (M : ℝ) := by grw [← big, ← C1]; linarith [K.cast_nonneg (α := ℝ)]
  have le : η ^ M ≤ η ^ K := pow_le_pow_of_le_one η0.le (by linarith [m.2]) (by norm_cast at KM; omega)
  refine (main η m _ ⟨pow_pos η0 K, le_rfl⟩ b mb a k a1 a2 (M * log η⁻¹ / 648) ?_).mono fun z h y y0 => ?_
  · rw [← inv_pow, log_pow]; linear_combination log η⁻¹ / 648 * big + 8 * C * half
  filter_upwards [h y y0, self_mem_nhdsWithin] with δ h δ0 δ' p
  obtain ⟨f, s, D, B, H, ε, e, plain, skew, deg, size, across, small, gen, h⟩ := h _ ⟨lt_min δ0 p, min_le_left ..⟩
  obtain ⟨N, B, A, eq, n, l, r, present⟩ := present (η := η) s gen across e (by linarith [m.2]) small
  simp only [mul_assoc D, ← prod_add] at eq size
  refine ⟨_, D, N, B, A, plain.mono le_rfl (min_le_right ..), fun x h => by grw [skew x h, ← inv_pow, log_pow, ← mul_assoc, KM], deg,
    fun i => (size i).mono (by linear_combination (1 - 3 / 648) * M * b ^ 2 * (one_half_pos.trans_le half)), eq, n, l, r, fun c t Z H mem pt dZ sZ => ?_⟩
  filter_upwards [h c t Z H mem (pt.mono le) (dZ.mono fun _ => le) sZ, 𝓛.eventually_isBaseAt ∅] with p h base
  refine present (base.over.mul (dZ.over.mul (over_prod S j t))) ?_
  convert h using 1
  exacts [mul_fin k (a + c), by ring]

end RankTwoForms.Heights.Poles
