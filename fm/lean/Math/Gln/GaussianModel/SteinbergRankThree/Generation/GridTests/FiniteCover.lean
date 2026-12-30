import Gln.GaussianModel.SteinbergRankThree.Generation.GridTests.TwoTests
import Gln.GaussianModel.SteinbergRankThree.PadicHalfSpace.Ideals.DiagonalWeight

noncomputable section

namespace SteinbergRankThree.CoordinateGeneration.Patch
open Half Submodule Peaks Filter Topology
open scoped NNReal MatrixGroups

variable [Datum] {𝕜 : Coef} {X G P : Type} {R₀ R L : ℕ} {K : ℝ≥0} {A : Set SL(3, ℚ_[ℓ])} {y z : Hs}

theorem finite_of_scattered (h : Scattered K A) (k : 1 < K) (z : Hs) (R) : {γ ∈ A | γ • z ∈ region Hs R}.Finite := by
  obtain ⟨R₀, m⟩ := exists_region z
  obtain ⟨S, c, hS⟩ := exists_isCompact (R₀ ⊔ R)
  have v : Continuous fun γ : SL(3, ℚ_[ℓ]) => (γ • z).vec := continuous_pi fun i => by
    have f (i) : Continuous fun γ : SL(3, ℚ_[ℓ]) => z.form (γ i) := z.form.continuous_on_pi.comp (by fun_prop)
    exact (((f 2).inv₀ fun γ => z.factor_ne_zero γ.toGL).mul (f i)).congr fun γ => (z.vec_smul γ.toGL i).symm
  obtain ⟨t, -, ht⟩ := c.elim_nhds_subcover (fun γ => {δ | spread (γ • z) (δ • z) = 1}) fun γ _ =>
    (((continuous_const.mul (continuous_const.sub v).nnnorm).tendsto' γ 0 (show height (γ • z) * ‖(γ • z).vec - _‖₊ = 0 by simp)).eventually_lt_const one_pos).mono
      fun _ => spread_eq_one_of_lt
  refine (t.finite_toSet.biUnion (t := fun γ => {δ ∈ A | spread (γ • z) (δ • z) = 1}) fun γ _ => Set.Subsingleton.finite fun a p b q =>
    h.eq p.1 q.1 fun l => ((l z).trans (spread_triangle _ (γ • z) _)).not_gt ?_).subset fun γ p => ?_
  · rwa [spread_comm, p.2, q.2, mul_one]
  · simpa [p.1] using ht (hS γ z (region_mono le_sup_left m) (region_mono le_sup_right p.2))

theorem mem_of_spread {n : ℕ} (m : z ∈ region Hs R) (h : spread y z ≤ ℓ ^ n) : y ∈ region Hs (n + R) := by
  rw [mem_region_iff_height] at m ⊢; grw [height_le_spread z y, spread_comm, h, m, pow_add]

theorem exists_cover (h : Scattered K A) (k : 1 < K) (m : z ∈ region Hs R₀) (R) : ∃ C : Finset _, ↑C ⊆ A ∧
    (∀ γ ∈ C, ∀ x ∈ region Hs R₀, γ • x ∈ region Hs (4 * R₀ + (4 + R))) ∧ ∀ γ ∈ A, ∀ w ∈ region Hs R₀, ∀ y ∈ region Hs R, gap (γ • w) y < 1 → γ ∈ C := by
  obtain ⟨C, e⟩ := ((finite_of_scattered h k z _).subset (t := {γ ∈ A | ∀ x ∈ region Hs R₀, γ • x ∈ region Hs (4 * R₀ + (4 + R))})
    fun γ p => ⟨p.1, p.2 z m⟩).exists_finset
  refine ⟨C, fun γ p => ((e γ).1 p).1, fun γ p => ((e γ).1 p).2, fun γ p w a y b l => (e γ).2 ⟨p, fun x c =>
    mem_of_spread (mem_of_spread b (spread_le_of_gap l)) ?_⟩⟩
  grw [spread_sl_smul, spread_le_height, mem_region_iff_height.1 a, mem_region_iff_height.1 c]; exact le_of_eq (by ring)

theorem exists_offset_le (R L) : ∃ c : ℕ, ∀ w ∈ region Hs R, ∀ (γ : SL(3, ℚ_[ℓ])) y, ∀ ν < 1, gap (γ • w) y ≤ ν → ∀ i, ‖offset R L w (γ⁻¹ • y) i‖₊ ≤ ℓ ^ c * ν := by
  obtain ⟨C, h⟩ := exists_gap_le (4 + R)
  obtain ⟨c, hc⟩ := pow_unbounded_of_one_lt (ℓ ^ L / ℓ ^ R * C : ℝ≥0) one_lt_ell
  refine ⟨c, fun w m γ y ν l k i => ?_⟩
  rw [← gap_sl_smul γ⁻¹, inv_smul_smul, gap_comm] at k
  grw [nnnorm_offset, ← hc.le, ← k, mul_assoc, ← (h _ (mem_of_spread m (spread_le_of_gap (k.trans_lt l))) w (region_mono le_add_self m)).2]
  exact mul_le_mul' le_rfl (nnnorm_le_pi_nnnorm ((γ⁻¹ • y).vec - w.vec) i.castSucc)

theorem pull_pull (f : X → P) (g : P → G) (M : Submodule 𝕜.int (G → Cl)) : pull f (pull g M) = pull (fun a => g (f a)) M := (Submodule.map_comp ..).symm

theorem pull_choices (f : X → P) (g : P → G) : pull f (choices 𝕜 g) = choices 𝕜 fun a => g (f a) := pull_span_family f (ind g)

theorem le_of_restrict {M W : Submodule 𝕜.int (X → Cl)} {Y σ τ} (D : Set X) (a : M ≤ Bd 𝕜 Y σ) (b : W ≤ Bd 𝕜 Y σ) (l : ∀ x ∈ Y, x ∉ D → σ x ≤ τ x)
    (h : pull (fun x : D => x.1) M ≤ pull (fun x : D => x.1) W + Bd 𝕜 .univ fun x : D => τ x) : M ≤ W + Bd 𝕜 Y τ := fun f m => by
  obtain ⟨_, ⟨g, k, rfl⟩, r, hr, e⟩ := mem_sup.1 (h ⟨f, m, rfl⟩)
  refine mem_sup.2 ⟨g, k, f - g, fun x y => ?_, add_sub_cancel ..⟩
  obtain rfl := eq_sub_of_add_eq' e
  by_cases d : x ∈ D; exacts [hr ⟨x, d⟩ trivial, (sub_mem (a m) (b k) x y).trans (l x y d)]

set_option maxHeartbeats 400000 in
theorem solves_of_follows (hL : 2 * R₀ < L) : ∃ (K : ℝ≥0) (C : ℕ), 0 < C ∧ ∀ j, ∃ b₀ : ℕ, ∀ (s s' : Fin 2 → Grid j → SL(3, ℚ_[ℓ])) b,
    (∀ i w, ∀ z ∈ region Hs R₀, s i w • z ∈ region Hs R₀ ∧ s' i w • z ∈ region Hs R₀) →
    (∀ z ∈ region Hs R₀, ∀ 𝕜 : Coef, 𝕜.Has z → ∃ (m : _) (V : Fin 2 → _), (∀ i, Follows 𝕜 R₀ L z m (V i) (s i) (s' i)) ∧
      m ≤ Sec 𝕜 (region _ R₀) 1 * ((𝕜.int ∙ V 0) + (𝕜.int ∙ V 1)) ∧ linear 𝕜 R₀ z ^ b ≤ m ^ b₀) →
    Solves (fun i => ⟨Grid j, s i, s' i, C * ℓ ^ j⟩) R₀ b K := by
  obtain ⟨K, w, w0, im⟩ := exists_imitation R₀ (L + 2)
  obtain ⟨c, hc⟩ := exists_loses R₀
  refine ⟨K ⊔ 2, 448 * w, by omega, fun j => ?_⟩
  have jd := Nat.lt_pow_self (n := j) (Nat.Prime.one_lt (p := ℓ) Fact.out)
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_one.2 (Nat.zero_lt_of_lt jd)
  obtain ⟨c', off⟩ := exists_offset_le R₀ (L + j)
  refine ⟨2 * (224 * d + 7), fun s s' b maps H => ⟨7 * c' + 2 * (L + 2 + c * w) * (224 * ℓ ^ j), fun R => ⟨4 * R₀ + (4 + R), fun z hz 𝕜 has N hN => ?_⟩⟩⟩
  obtain ⟨m, V, F, gen, lin⟩ := H z hz 𝕜 has
  choose A B cl near using hN
  have weak {A} (h : Scattered (K ⊔ 2) A) : Scattered K A := h.imp fun _ _ k z => le_sup_left.trans (k z)
  choose C₁ sub₁ map₁ mem₁ using fun i => exists_cover (cl i).left (by simp) hz R
  choose C₂ sub₂ map₂ mem₂ using fun i => exists_cover (cl i).right (by simp) hz R
  replace im i : ∀ᶠ n in atTop, Imitates 𝕜 R₀ (L + 2) w (C₁ i ×ˢ C₂ i) R (224 * ℓ ^ j * n) := (tendsto_id.const_mul_atTop' (by omega)).eventually
    (im 𝕜 _ _ ⟨weak (cl i).1, weak (cl i).2, weak (cl i).3⟩ _ (by rw [Finset.coe_product]; exact Set.prod_mono (sub₁ i) (sub₂ i)) R)
  filter_upwards [eventually_all.2 im, eventually_gt_atTop 0] with n im n0 ε ε0 X x u Y
  change Fin 2 → X → Grid j at u
  let ν (a) := N 0 (u 0 a) (x a) (Y 0 a) ⊔ N 1 (u 1 a) (x a) (Y 1 a)
  let Ω := {a | x a ∈ region Hs R₀ ∧ ∀ i, Y i a ∈ region _ R}
  obtain ⟨k, hk⟩ : ∃ k, k = 224 * ℓ ^ j * n := ⟨_, rfl⟩
  let ω (a) := ∏ i, canon₂ (Y i a) ^ (2 * (w * k))
  change _ * _ * target 𝕜 _ _ u Y ≤ _ * source 𝕜 R _ u Y + Bd 𝕜 Ω _
  simp only [show 448 * w * ℓ ^ j * n = 2 * (w * k) by rw [hk]; ring]
  suffices key : ell 𝕜 X ^ (2 * (L + 2 + c * w) * k) * pull x m ^ (2 * (224 * d * n + 7 * n)) * target 𝕜 (4 * R₀ + (4 + R)) (2 * (w * k)) u Y ≤
      pull x (Sec 𝕜 (region _ R₀) 1) * source 𝕜 R (2 * (w * k)) u Y + Bd 𝕜 Ω fun a => ω a * (ε ⊔ (ℓ ^ c' * ν a) ^ (7 * n)) by
    refine le_trans ?_ ((mul_le_mul' (le_refl (mult _ _ (ℓ ^ (c' * (7 * n))))) key).trans ?_)
    · grw [pow_mul (pull x _) b, ← map_pow (pull x) _ b, lin, map_pow, mult_pow, mult_pow, hk]; exact le_of_eq (by simp only [ell]; ring)
    · rw [mul_add]; refine add_le_add mult_mul_le fun _ h a m => ?_
      obtain ⟨f, hf, rfl⟩ := mem_mult_mul.1 h
      grw [Pi.mul_apply, nnnorm_mul, hf a m, mul_left_comm, mul_max]
      refine mul_le_mul' le_rfl (max_le_max (mul_le_of_le_one_left' (IsUltrametricDist.nnnorm_natCast_le_one Cl _)) (le_of_eq ?_))
      simp [mul_pow, ← pow_mul, ell_pos.ne', ν]
  have bd {R'} (l : R ≤ R') (i) : sections 𝕜 R' (2 * (w * k)) (Y i) ≤ Bd 𝕜 Ω fun a => canon₂ (Y i a) ^ (2 * (w * k)) :=
    pull_le_Bd (Y i) fun a m => region_mono l (m.2 i)
  have tg {R'} (l : R ≤ R') : target 𝕜 R' (2 * (w * k)) u Y ≤ Bd 𝕜 Ω ω := by
    grw [target, bd l 0, bd l 1, mul_Bd (choices_le_Bd (u 0)), mul_Bd (choices_le_Bd (u 1)), Bd_mul]; exact Bd_mono (by simp [ω])
  refine le_of_restrict {a ∈ Ω | ℓ ^ c' * ν a < 1} (σ := ω) ?_ ?_ (fun a m h => ?_) ?_
  · refine (mul_le_mul' ?_ (tg (by omega))).trans (mul_Bd (pull_le_Bd x (τ := 1) fun _ m => m.1))
    grw [ell_le, one_pow, one_mul, ← map_pow, pow_le_sec (F 0).le]
  · refine (mul_le_mul' le_rfl (le_trans ?_ (tg le_rfl))).trans (mul_Bd (pull_le_Bd x (τ := 1) fun _ m => m.1))
    exact add_le (mul_le_mul' (le_mul_of_one_le_left' (one_le_choices _)) le_rfl) (mul_le_mul' le_rfl (le_mul_of_one_le_left' (one_le_choices _)))
  · exact le_mul_of_one_le_right' (le_sup_of_le_right (one_le_pow₀ (not_lt.1 fun l => h ⟨m, l⟩)))
  have (i) (a : {a ∈ Ω | ℓ ^ c' * ν a < 1}) : ∃ (γ : C₁ i ×ˢ C₂ i) (y : _), Y i a = moved γ y ∧
      ‖offset R₀ (L + j) (s i (u i a) • z, s' i (u i a) • x a) y‖₊ ≤ ℓ ^ c' * ν a := by
    have le : N i (u i a) (x a) (Y i a) ≤ ν a := by fin_cases i; exacts [le_sup_left, le_sup_right]
    have lt : ν a < 1 := (le_mul_of_one_le_left' (one_le_pow₀ one_lt_ell.le)).trans_lt a.2.2
    obtain ⟨γ, hγ, δ, hδ, p, q⟩ := near i _ _ _ (le.trans_lt lt)
    have m := mem_region_prod.1 (a.2.1.2 i)
    have m₁ := (maps i (u i a) z hz).1
    have m₂ := (maps i (u i a) _ a.2.1.1).2
    exact ⟨⟨(γ, δ), Finset.mk_mem_product (mem₁ i γ hγ _ m₁ _ m.1 ((p.trans le).trans_lt lt)) (mem₂ i δ hδ _ m₂ _ m.2 ((q.trans le).trans_lt lt))⟩,
      (γ⁻¹ • (Y i a).1, δ⁻¹ • (Y i a).2), by simp [moved], pi_nnnorm_le_iff.2 (Sum.forall.2 ⟨off _ m₁ γ _ _ lt (p.trans le), off _ m₂ δ _ _ lt (q.trans le)⟩)⟩
  choose γ y hY hy using this
  simp only [map_mul, map_pow, map_add, target, source, sections, pull_pull, pull_choices, pull_mult]
  refine on_discs (X := {a ∈ Ω | ℓ ^ c' * ν a < 1}) (x := fun a => x a) (Y := fun i a => Y i a) (ρ := fun a => ε ⊔ (ℓ ^ c' * ν a) ^ (7 * n))
    (C := fun i => C₁ i ×ˢ C₂ i) (M := L + 2) (w := w) (k := k) (e := 224 * d * n) (N := 7 * n) (R := R) hc F gen hL hz has (fun i w x m => mem_region_prod.2 ⟨(maps i w z hz).1, (maps i w x m).2⟩) (hk ▸ im)
    (fun i c h y m => mem_region_prod.2 ((mem_region_prod.1 m).imp (map₁ i _ (Finset.mem_product.1 h).1 _) (map₂ i _ (Finset.mem_product.1 h).2 _)))
    (by omega) (by rw [gridDegree, hd, Nat.add_sub_cancel]; ring) ?_ (by rw [hk, hd]; grind) (fun a => a.2.1.1) (fun i a => u i a) γ y
    (fun i a => (hy i a).trans a.2.2.le) (fun i a => le_sup_of_le_right (pow_le_pow_left' (hy i a) _)) ε0 (fun _ => le_sup_left) hY
  have : j * n ≤ d * n := by gcongr; omega
  rw [hk, hd]; ring_nf; nlinarith [Nat.zero_le (L * n), Nat.zero_le (d * n)]

end SteinbergRankThree.CoordinateGeneration.Patch
