import Gln.GaussianModel.SteinbergRankThree.Generation.GridTests.OneTest

noncomputable section

namespace SteinbergRankThree.CoordinateGeneration.Patch
open Half Submodule Peaks
open scoped NNReal MatrixGroups

variable [Datum] {𝕜 : Coef} {X G P : Type} {R₀ R R' L j M w k n : ℕ} {ρ σ : X → ℝ≥0} {ε : ℝ≥0}

abbrev Cluster := SL(3, ℚ_[ℓ]) × SL(3, ℚ_[ℓ])

variable (𝕜)

def Imitates (R₀ M w : ℕ) (C : Finset Cluster) (R k : ℕ) : Prop := ∀ c ∈ C, ∀ d ≤ k, ∀ ε > (0 : ℝ≥0), ∀ p ∈ differences 𝕜 R₀ ^ d * affine 𝕜 R₀ ^ k,
  ∃ f ∈ Sec 𝕜 (region _ R) (canon₂ ^ (2 * (w * k))), onCluster (w * k) c f - p ∈ small 𝕜 R₀ (M * k) d ε ∧
    ∀ c' ∈ C, c' ≠ c → onCluster (w * k) c' f ∈ small 𝕜 R₀ (M * k) d ε

def sections (R n : ℕ) (Y : X → Hs × Hs) := pull Y (Sec 𝕜 (region _ R) (canon₂ ^ n))

def source (R n : ℕ) (u : Fin 2 → X → G) (Y : Fin 2 → X → Hs × Hs) :=
  sections 𝕜 R n (Y 0) * (choices 𝕜 (u 1) * sections 𝕜 R n (Y 1)) + choices 𝕜 (u 0) * sections 𝕜 R n (Y 0) * sections 𝕜 R n (Y 1)

def target (R n : ℕ) (u : Fin 2 → X → G) (Y : Fin 2 → X → Hs × Hs) := choices 𝕜 (u 0) * sections 𝕜 R n (Y 0) * (choices 𝕜 (u 1) * sections 𝕜 R n (Y 1))

variable {𝕜}

theorem onCluster_eq_mul (n c f y) : onCluster n c f y = onCluster n c 1 y * f (moved c y) := by
  rw [onCluster_apply, onCluster_apply, Pi.one_apply]; ring

theorem one_le_onCluster (n c y) : 1 ≤ canon₂ (moved c y) ^ (2 * n) * ‖onCluster n c 1 y‖₊ := by
  have h : ‖spikeProd y‖₊ ≤ canon₂ y ^ 2 := by rw [spikeProd, canon₂, nnnorm_mul, mul_pow]; exact mul_le_mul' (spike_le _) (spike_le _)
  rw [onCluster_apply, Pi.one_apply, nnnorm_div, nnnorm_one, mul_one_div, one_le_div₀ (nnnorm_pos.2 (by simp [twist_ne_zero, spikeProd]))]
  grw [weight_moved, nnnorm_pow, nnnorm_mul, h]; exact le_of_eq (by ring)

theorem mul_le_sec [Leaf P] {Y : Set P} {A B} (a : A ≤ Sec 𝕜 Y 1) (b : B ≤ Sec 𝕜 Y 1) : A * B ≤ Sec 𝕜 Y 1 :=
  mul_le.2 fun _ h _ k => (Integral 𝕜 Y).mul_mem (a h) (b k)

theorem one_le_sec [Leaf P] {Y : Set P} : 1 ≤ Sec 𝕜 Y 1 := one_le.2 (Integral 𝕜 Y).one_mem

theorem pow_le_sec [Leaf P] {Y : Set P} {A} (a : A ≤ Sec 𝕜 Y 1) : ∀ n : ℕ, A ^ n ≤ Sec 𝕜 Y 1
  | 0 => one_le_sec
  | n + 1 => mul_le_sec (pow_le_sec a n) a

theorem differences_le_sec : differences 𝕜 R ≤ Sec 𝕜 (region _ R) 1 := span_family_le_iff.2 fun i => sub_mem (x := fun y : Hs × Hs => scaled R i y.2)
  ⟨(scaled_mem i).1.comp isFn_snd, fun _ m => (scaled_mem (𝕜 := 𝕜) i).2 _ (mem_region_prod.1 m).2⟩
  ⟨(scaled_mem i).1.comp isFn_fst, fun _ m => (scaled_mem (𝕜 := 𝕜) i).2 _ (mem_region_prod.1 m).1⟩

theorem affine_le_sec : affine 𝕜 R ≤ Sec 𝕜 (region _ R) 1 := sup_le (sup_le one_le_sec <| span_family_le_iff.2 fun i =>
  ⟨(scaled_mem i).1.comp isFn_fst, fun _ m => (scaled_mem (𝕜 := 𝕜) i).2 _ (mem_region_prod.1 m).1⟩) differences_le_sec

theorem Imitates.le {C} (h : Imitates 𝕜 R₀ M w C R k) (γ : X → C) {y : X → Hs × Hs} (hy : ∀ a, y a ∈ region _ R₀) (ε0 : 0 < ε) (ε1 : ε ≤ 1) (ερ : ∀ a, ε ≤ ρ a)
    (d) (dk : d ≤ k) : choices 𝕜 γ * pull y (differences 𝕜 R₀ ^ d * affine 𝕜 R₀ ^ k) ≤
      ((𝕜.int ∙ fun a => onCluster (w * k) (γ a) 1 (y a)) * sections 𝕜 R (2 * (w * k)) fun a => moved (γ a) (y a)) ⊓ Bd 𝕜 .univ 1 +
        choices 𝕜 γ * pull y (mult _ _ (ℓ ^ (M * k)) * differences 𝕜 R₀ ^ d * Sec 𝕜 (region _ R₀) 1) + Bd 𝕜 .univ ρ := by
  classical
  conv_lhs => rw [show choices 𝕜 γ = _ from span_range_eq_iSup (v := ind γ), iSup_mul]
  refine iSup_le fun c _ m => ?_
  obtain ⟨_, ⟨p, hp, rfl⟩, rfl⟩ := mem_span_singleton_mul.1 m
  obtain ⟨f, hf, h₁, h₂⟩ := h c c.2 d dk ε ε0 p hp
  have (b : C) : onCluster (w * k) b f - (if b = c then p else 0) ∈ small 𝕜 R₀ (M * k) d ε := by
    split_ifs with e; exacts [e ▸ h₁, by rw [sub_zero]; exact h₂ b b.2 (Subtype.coe_ne_coe.2 e)]
  choose g hg r hr e using fun b => mem_sup.1 (this b)
  have bd (b : C) : onCluster (w * k) b f ∈ Sec 𝕜 (region _ R₀) 1 := by
    rw [← eq_sub_iff_add_eq.1 (e b)]
    refine add_mem (add_mem (mul_le_sec (mul_le_sec ((mult_le_one _).trans one_le_sec) (pow_le_sec differences_le_sec d)) le_rfl (hg b))
      (Sec_mono le_rfl (fun _ _ => ε1) (hr b))) ?_
    split_ifs; exacts [mul_le_sec (pow_le_sec differences_le_sec d) (pow_le_sec affine_le_sec k) hp, zero_mem _]
  refine mem_of_eq (sub_mem_sup (sub_mem_sup (mem_inf.2 ⟨mul_mem_mul (mem_span_singleton_self _) ⟨f, hf, rfl⟩, fun a _ => ?_⟩)
    (glue_mem γ (f := fun b => g b ∘ y) fun b => ⟨_, hg b, rfl⟩)) (t := fun a => r (γ a) (y a)) fun a _ => ((hr _).2 _ (hy a)).trans (ερ a)) fun a => ?_
  · have := (bd (γ a)).2 _ (hy a); rwa [onCluster_eq_mul] at this
  have := congrFun (e (γ a)) (y a)
  simp [ind_apply, ite_apply, ← onCluster_eq_mul] at this ⊢; linear_combination this

def Loses (R₀ c : ℕ) : Prop := ∀ {𝕜 X R} {C : Finset Cluster}, (∀ c ∈ C, Set.MapsTo (moved c) (region _ R₀) (region _ R)) → ∀ n (γ : X → C) y,
  ell 𝕜 X ^ (c * n) * ((𝕜.int ∙ fun a => onCluster n (γ a) 1 (y a)) * sections 𝕜 R (2 * n) fun a => moved (γ a) (y a)) ≤
    choices 𝕜 γ * pull y (Sec 𝕜 (region _ R₀) 1)

theorem exists_loses (R₀) : ∃ c, Loses R₀ c := by
  obtain ⟨Λ, h⟩ := exists_onCluster_le R₀
  obtain ⟨c, hc⟩ := pow_unbounded_of_one_lt Λ one_lt_ell
  refine ⟨c, fun {𝕜 X R C} maps n γ y => ?_⟩
  rw [← mult_pow]; intro _ m
  obtain ⟨_, m', rfl⟩ := mem_mult_mul.1 m
  obtain ⟨_, ⟨f, ⟨i, hf⟩, rfl⟩, rfl⟩ := mem_span_singleton_mul.1 m'
  refine mem_of_eq (glue_mem γ (f := fun b a => ℓ ^ (c * n) * onCluster n b f (y a))
    fun b => ⟨fun y => ℓ ^ (c * n) * onCluster n b f y, ⟨by is_fn, fun y m => ?_⟩, rfl⟩) (by simp [← onCluster_eq_mul])
  grw [nnnorm_mul, h y m n b f 1 (by simpa using hf _ (maps b b.2 m)), hc.le]; simp [← pow_mul, inv_mul_le_one]

set_option maxHeartbeats 400000 in
theorem on_discs {c z m e N} {V : Fin 2 → _} {s s' : Fin 2 → Grid j → SL(3, ℚ_[ℓ])} {C : Fin 2 → _} (hc : Loses R₀ c)
    (F : ∀ i, Follows 𝕜 R₀ L z m (V i) (s i) (s' i)) (gen : m ≤ Sec 𝕜 (region _ R₀) 1 * ((𝕜.int ∙ V 0) + (𝕜.int ∙ V 1))) (hL : 2 * R₀ < L)
    (hz : z ∈ region Hs R₀) (has : 𝕜.Has z) (maps : ∀ i w, ∀ x ∈ region Hs R₀, (s i w • z, s' i w • x) ∈ region _ R₀)
    (im : ∀ i, Imitates 𝕜 R₀ M w (C i) R k) (hC : ∀ i, ∀ c ∈ C i, Set.MapsTo (moved c) (region _ R₀) (region _ R'))
    (N0 : N ≠ 0) (he : e = gridDegree ℓ 4 j (2 * N)) (ha : (L + 1) * e + 2 * (L + j) * N < M * k) (ek : e + N ≤ k)
    {x : X → Hs} (hx : ∀ a, x a ∈ region Hs R₀) (u : Fin 2 → X → Grid j) (γ : ∀ i, X → C i) (y : Fin 2 → X → Hs × Hs)
    (hy : ∀ i a, ‖offset R₀ (L + j) (s i (u i a) • z, s' i (u i a) • x a) (y i a)‖₊ ≤ 1)
    (hρ : ∀ i a, ‖offset R₀ (L + j) (s i (u i a) • z, s' i (u i a) • x a) (y i a)‖₊ ^ N ≤ ρ a) (ε0 : 0 < ε) (ερ : ∀ a, ε ≤ ρ a)
    {Y} (hY : ∀ i a, Y i a = moved (γ i a) (y i a)) :
    ell 𝕜 X ^ (2 * (M + c * w) * k) * pull x m ^ (2 * (e + N)) * target 𝕜 R' (2 * (w * k)) u Y ≤
      pull x (Sec 𝕜 (region _ R₀) 1) * source 𝕜 R (2 * (w * k)) u Y + Bd 𝕜 .univ fun a => (∏ i, canon₂ (Y i a) ^ (2 * (w * k))) * ρ a := by
  obtain rfl : Y = fun i a => moved (γ i a) (y i a) := funext₂ hY
  obtain ⟨a, ea⟩ := Nat.exists_eq_add_one.2 (Nat.zero_lt_of_lt ha)
  have yR (i a) := mem_of_offset (by omega) (maps _ _ _ (hx a)) (hy i a)
  have lift {M} (h : M ≤ Bd 𝕜 .univ 1) : ∃ b : Mod (modulus 𝕜 hx ρ), b.val = M := ⟨bounded hx ρ h, rfl⟩
  obtain ⟨l, hl, l1⟩ := Mod.exists_le (μ := modulus 𝕜 hx ρ) (ell 𝕜 X) 1 ell_le
  obtain ⟨m', hm⟩ := lift ((pull_mono x (F 0).le).trans (pull_le_Bd x fun a _ => hx a))
  have m1 : m' ≤ 1 := Mod.le_def.2 (by rw [hm, map_one, mul_one]; exact le_add_right (pull_mono x (F 0).le))
  choose V' hV Vm using fun i => Mod.exists_le (𝕜.int ∙ V i ∘ x) m' ((span_singleton_le_iff_mem ..).2 (hm ▸ ⟨_, (F i).mem, rfl⟩))
  choose U hU using fun i => lift (choices_le_Bd (u i))
  let θ (i a) := onCluster (w * k) (γ i a) 1 (y i a)
  choose S hS using fun i => lift (inf_le_right (a := (𝕜.int ∙ θ i) * sections 𝕜 R (2 * (w * k)) fun a => moved (γ i a) (y i a)))
  choose S' hS' using fun i => lift ((hc (hC i) (w * k) (γ i) (y i)).trans
    ((mul_le_mul' le_rfl (pull_le_Bd (y i) fun a _ => yR i a)).trans (mul_Bd (choices_le_Bd _))))
  obtain ⟨n, hn⟩ := NNReal.exists_pow_lt_of_lt_one ε0 (inv_lt_one_of_one_lt₀ one_lt_ell)
  have l0 : l ^ n ≤ 0 := Mod.of_le_add <| le_add_left <| by
    rw [map_pow, hl, ← mult_pow]; exact (span_singleton_le_iff_mem ..).2 fun a _ => by simpa using hn.le.trans (ερ a)
  have key := Mod.le_def.1 <| Mod.mul_le_add_of_two_tests (S := S) (S' := S') (a := a) (c := 0) l1 l0 m1
    (Mod.le_def.2 <| le_add_right <| by simpa only [map_add, map_mul, hm, hV, pull_span, modulus_A] using pull_mono x gen) Vm fun i =>
    tested_of_points_in_grid_discs (F i) hL hz has (maps i) N0 he (by omega) ek hx (u i) (γ i) (y i) (hy i) (hρ i) l0 m1 hl hm (hV i) (hU i)
      (by rw [pow_zero, one_mul, hS']; exact hc (hC i) ..)
      (by rw [hS, ← ea]; exact (im i).le (γ i) (yR i) (lt_min ε0 one_pos) inf_le_right fun a => inf_le_left.trans (ερ a))
  simp only [map_mul, map_pow, map_add, hl, hm, hU, hS', hS] at key
  replace key : (𝕜.int ∙ θ 0 * θ 1) * (ell 𝕜 X ^ (2 * (M + c * w) * k) * pull x m ^ (2 * (e + N)) * target 𝕜 R' (2 * (w * k)) u fun i a => moved (γ i a) (y i a)) ≤
      (𝕜.int ∙ θ 0 * θ 1) * (pull x (Sec 𝕜 (region _ R₀) 1) * source 𝕜 R (2 * (w * k)) u fun i a => moved (γ i a) (y i a)) + Bd 𝕜 .univ ρ := by
    rw [← Set.singleton_mul_singleton, ← span_mul_span]
    refine le_trans ?_ (key.trans (add_le_add ?_ le_rfl))
    · grw [pow_le_pow_right_of_le_one' ell_le (by grind : 2 * a + 2 * (c * (w * k)) ≤ 2 * (M + c * w) * k)]
      exact le_of_eq (by simp only [target, θ]; ring)
    · grw [inf_le_left, inf_le_left]; exact le_of_eq (by simp only [source, modulus_A]; ring)
  intro f hf
  obtain ⟨_, h, r, hr, e⟩ := mem_sup.1 (key (mul_mem_mul (mem_span_singleton_self _) hf))
  obtain ⟨g, hg, rfl⟩ := mem_span_singleton_mul.1 h
  refine mem_sup.2 ⟨g, hg, f - g, fun a m => ?_, add_sub_cancel ..⟩
  obtain rfl : r = θ 0 * θ 1 * (f - g) := by linear_combination e
  dsimp only; grw [← hr a m]
  refine (le_mul_of_one_le_left' (one_le_mul (one_le_onCluster (w * k) (γ 0 a) (y 0 a)) (one_le_onCluster (w * k) (γ 1 a) (y 1 a)))).trans_eq ?_
  simp only [Fin.prod_univ_two, Pi.mul_apply, nnnorm_mul, θ]; ring

end SteinbergRankThree.CoordinateGeneration.Patch
