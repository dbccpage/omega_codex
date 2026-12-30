import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.Tower.Smoothing.Binomial
import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.Tower.Smoothing.LevelClasses
import Gln.GaussianModel.RankTwo.Multipliers.Balls.Gauss.PointwiseVariation
import Gln.GaussianModel.RankTwo.Multipliers.Balls.ErrorRules

noncomputable section
namespace RankTwoForms.Hybrid.Smoothing
open GaussianFoundations GaussianFoundations.Galois Maass Maass.Norms Lin.Sub Surf Filter Topology Nagata Finset

variable {K L : Ground} {O : Origin K} {E : Multiset Member} {C s r R v : ℝ} {Z : Finset ℕ} {μ : K.S.SystemClass₂} {Y : (Fun K.k).Sub Unit} {T : Set Site} {g : ℕ → Equiv.Perm Site} {d : ℕ}

abbrev level (g : ℕ → Equiv.Perm Site) (Y : (Fun K.k).Sub Unit) (d i : ℕ) := sorted (fun a => perm (g a) Y) d (i + 1)

theorem exists_drifts {M : Lin} [Tensor M] {ψ : Spot L.S.V.const L.S.V.field M} {Λ : ψ.Layers} {z : Centre K L} (y : K.S.V.field Y) (c : Copies ∅ T g) (t : T.Countable) (o : On T Y)
    (p : 0 < v) (short : Λ.length + 1 ≤ r / v) (slow : d * (z.layered Λ).motion Y ≤ C * (r / v) ^ 2) (c0 : 0 ≤ C) :
    ∃ f : ℕ → ℝ, (∀ i, 0 ≤ f i) ∧ ∑ i ∈ range (d + 1), f i ≤ (C + 2) * r ∧
      ∀ i, rk (level g Y d i) < 1 → ψ.share (z.vanishing (sys ⊤ (level g Y d i))) = f i / v / (1 - rk (level g Y d i)) := by
  obtain ⟨s, dis⟩ := Site.exists_disjoint (Set.countable_iUnion fun i => t.image (g i)) Λ.countable
  simp only [Set.image_iUnion, Set.disjoint_iUnion_right] at dis
  have oy (i) : On (s '' (g i '' T)) (perm (s * g i) Y) := by simpa [perm_mul]
  have key := (z.layered Λ).sum_drift_le y (fun i j n => (Set.disjoint_image_iff s.injective).2 (c.pairwise n)) dis oy ⌈r / v⌉₊ d (d + 2)
  have nonneg (X) : 0 ≤ (z.layered Λ).drift X := exc_nonneg ..
  have pos : 0 < r / v := short.trans_lt' (by positivity)
  refine ⟨fun i => (z.layered Λ).drift (level (s * g ·) Y d i) * v, fun _ => mul_nonneg (nonneg _) p.le, ?_, fun i l => ?_⟩
  · have := le_of_mul_le_mul_left (c := C * (r / v)) (key.trans (slow.trans (by linear_combination C * (r / v) * Nat.le_ceil (r / v)))) (by positivity)
    rw [sum_range_succ'] at this
    rw [← sum_mul, ← le_div_iff₀ p, mul_div_assoc]
    linarith [Nat.ceil_lt_add_one pos.le, nonneg (sorted (fun a => perm (s * g a) Y) d 0)]
  · have e : perm s (level g Y d i) = level (s * g ·) Y d i := by simp [level, perm_mul]
    rw [← (perm s).rk_eq, e] at l ⊢
    rw [← sys_perm s, Lax.map_top, e, mul_div_cancel_right₀ _ p.ne']
    exact z.share_eq_drift Λ (Class.sorted _ fun _ _ => K.S.V.field.perm_mem _ y) l (Class.sorted _ fun a _ => On.compl (oy a) (dis a))

theorem above_level (y : K.S.V.Subsheaf Y) (c : Copies ∅ T g) (o : On T Y) {j} (h : Above (saving ((K.S.V.height j).emb Y)) 0 v) {i} (l : i ≤ d) :
    Above (saving ((K.S.V.height j).emb (level g Y d i))) 0 (4 * d * v) := by
  have o' := (K.S.V.height j).emb.toPPoint.on y.1 o
  rw [(sorted_rel (fun X b => K.S.V.field X ∧ (K.S.V.height j).emb X = b) ⟨Class.top _, by simp⟩ ⟨Class.bot _, by simp⟩
    (fun a b => ⟨Class.sup _ a.1 b.1, by rw [PHom.map_sup _ a.1 b.1, a.2, b.2]⟩) (fun a b => ⟨Class.inf _ a.1 b.1, by rw [PHom.map_inf _ a.1 b.1, a.2, b.2]⟩)
    (fun a _ => ⟨K.S.V.field.perm_mem (g a) y.1, PartialFieldEmb.map_perm _ _ y.1⟩) _).2]
  exact above_saving (c.indep o' o') (by simpa using y.2 j) (by unfold saving at *; simpa [ht_perm, y.2 j]) (by omega)

structure Seed (O : Origin K) (E : Multiset Member) (C : ℝ) (Z : Finset ℕ) (s : ℝ) (μ : K.S.SystemClass₂) where
  m : ℕ
  pos : 0 < m
  Y : (Fun K.k).Sub Unit
  fixed : K.S.Fixed (sys ⊤ Y)
  cls : K.S.cls (sys ⊤ Y) = (s * m) • μ
  tame (i) : Above (saving ((K.S.V.height i).emb Y)) 0 ((1 - rk Y) * (C * s * m) ^ 2)
  motion {z : ℕ} (p : 0 < (z : ℝ)⁻¹) : z ∈ Z → ∀ᶠ n in 𝒩, ∃ Λ : (O.spot K.centre ⟨E, _, p⟩ ((n + 1) * m)).Layers,
    Λ.length = n + 1 + 1 ∧ (K.centre.layered Λ).motion Y / (1 - rk Y) ≤ C / z

variable (S : Seed O E C Z s μ) (c0 : 0 < C) (s0 : 0 < s) (big : 8 ≤ R) (fine : ∀ z ∈ Z, 0 < (z : ℝ)⁻¹ ∧ 3 * √z ≤ R)
include S c0 s0 big fine

theorem Seed.eventually_level : ∀ᶠ n in 𝒩, ∃ (X : _) (σ : ℝ), (K.S.Fixed X ∧
    ∀ i, Above (fun Λ => K.S.V.family.deg (fun _ => X) i - (K.S.V.height i).tilt X Λ) 0 ((16 * C * (s * R) * ((n + 1) * S.m : ℕ)) ^ 2 / 2)) ∧
    (((n + 1) * S.m : ℕ) : ℝ)⁻¹ • K.S.cls X = σ • μ ∧ s * R / 160 ≤ σ ∧
    ∀ z (m : z ∈ Z), (O.spot K.centre ⟨E, _, (fine z m).1⟩ ((n + 1) * S.m)).share (K.centre.vanishing X) ≤ 16 * (#Z + 1) * (C + 2) / (s * R * √z) * σ := by
  obtain ⟨m, m0, Y, fixed, cls, tame, motion⟩ := S
  obtain ⟨-, -, q, y⟩ := fixed_sys.1 fixed
  replace q : 0 < 1 - rk Y := by simpa [exc] using q
  rw [top_inf_eq] at y
  obtain ⟨T, t, o⟩ := exists_on Y
  obtain ⟨g, c, -⟩ := exists_copies ℕ Set.countable_empty t t (Set.empty_disjoint _)
  filter_upwards [eventually_all.2 fun z : Z => motion (fine z z.2).1 z.2] with n h
  have R0 : 0 < R := by linarith
  have eight : 8 ≤ R * (n + 1) := big.trans (le_mul_of_one_le_right R0.le (by simp))
  obtain ⟨d, r, e, lo, hi⟩ : ∃ (d : ℕ) (r : ℝ), d * (1 - rk Y) = r ^ 2 ∧ R * (n + 1) ≤ r ∧ r ≤ 2 * (R * (n + 1)) := by
    refine ⟨⌈(R * (n + 1)) ^ 2 / (1 - rk Y)⌉₊, _, (Real.sq_sqrt (by positivity)).symm, Real.le_sqrt_of_sq_le ((div_le_iff₀ q).1 (Nat.le_ceil _)),
      Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩⟩
    grw [(Nat.ceil_lt_add_one (by positivity)).le, add_one_mul, div_mul_cancel₀ _ q.ne']
    nlinarith [rk_nonneg Y]
  have r0 : 0 < r := by linarith
  have z0 (z : Z) : 0 < √z := Real.sqrt_pos.2 (inv_pos.1 (fine z z.2).1)
  choose Λ len slow using h
  choose f f0 sum share using fun z : Z => exists_drifts (d := d) (r := r) (C := C) (z := K.centre) (Λ := Λ z) y.1 c t o (z0 z)
    (by rw [len, le_div_iff₀ (z0 z)]; push_cast; nlinarith [(fine z z.2).2, z0 z, n.cast_nonneg (α := ℝ)])
    (by rw [_root_.div_pow, Real.sq_sqrt (by simp), ← e]; linear_combination (d : ℝ) * (div_le_iff₀ q).1 (slow z)) c0.le
  obtain ⟨i, l, rank, heavy, cheap⟩ := exists_level (f := fun i => ∑ z, f z i) (D := (#Z + 1) * ((C + 2) * r)) (rk_nonneg Y) (rk_le_one Y) (eight.trans lo) e
    (fun i => sum_nonneg fun z _ => f0 z i) (by positivity) (by
      rw [sum_comm]; exact (sum_le_sum fun z _ => sum z).trans (by simp only [sum_const, nsmul_eq_mul]; gcongr; simp))
  have chern := chern_sorted y (sub_pos.1 q) (c.indep o o) d i
  generalize (d - i) * (binTail (rk Y) d i - binTail (rk Y) d (i + 1)) = a at heavy cheap chern
  rw [← c.rk_sorted o] at rank
  have w : 0 < 1 - rk (level g Y d i) := by linarith
  have a0 : 0 < a := by linarith
  have sub : K.S.V.Subsheaf (level g Y d i) := Class.sorted _ (by simp [y])
  have x : K.S.Fixed (sys ⊤ (level g Y d i)) := fixed_sys.2 ⟨Class.top _, sub.1, by simpa [exc] using w, by simpa⟩
  refine ⟨_, s * a / ((1 - rk (level g Y d i)) * (n + 1)), ⟨x, fun j δ p k => ?_⟩, ?_, ?_, fun z mem => ?_⟩
  · simp only [deg_sub_tilt x, riemannSum_div]
    grw [above_level y c o (tame j) l δ p k, ← mul_assoc, mul_assoc 4, e, hi, ← show 1 / 8 ≤ 1 - rk (level g Y d i) by linarith]
    push_cast; linarith
  · rw [(eq_inv_smul_iff₀ w.ne').2 chern, cls]
    match_scalars; field_simp
  · rw [le_div_iff₀ (by positivity)]
    grw [sub_le_self 1 (rk_nonneg _)]
    linear_combination s / 160 * (lo + heavy)
  · have := z0 ⟨z, mem⟩
    refine (share ⟨z, mem⟩ i (sub_pos.1 w)).trans_le ?_
    grw [single_le_sum (fun z _ => f0 z i) (mem_univ _), (le_div_iff₀ (by positivity)).2 cheap]
    dsimp at this ⊢
    field_simp
    linarith

theorem Seed.exists_root (deg : 1 / 2 ≤ μ.1 0) : ∃ (u : ℕ → ℕ) (X : _) (σ : ℝ), (∀ n, 0 < u n) ∧ Tendsto u 𝒩 atTop ∧ σ ∈ Set.Ioc 0 (32 * C * (s * R)) ∧
    (fam K u).NormLe X (2560 * C * σ) ∧ HasTerms ((fam K u).cls X) (fun _ => σ • μ) ∧
    ∀ z (m : z ∈ Z), O.variation ⟨E, _, (fine z m).1⟩ u X ≤ 16 * (#Z + 1) * (C + 2) / (s * R * √z) * σ := by
  obtain ⟨X, h⟩ := (S.eventually_level c0 s0 big fine).choice
  obtain ⟨σ, h⟩ := h.choice
  have R0 : 0 < R := by linarith
  have pos (n : ℕ) := mul_pos n.add_one_pos S.pos
  obtain ⟨conv, norm⟩ := normLe_of_terms pos (by positivity) (h.mono fun _ h => h.1)
  have μ0 : 0 < μ.1 0 := by linarith
  have t : Tendsto σ 𝒩 _ := ((conv.tendsto 0).div_const (μ.1 0)).congr' <| h.mono fun n h => by
    have := congr($(h.2.1).1 0)
    simp only [Prod.smul_fst, Pi.smul_apply, h.1.1.cls_fst, smul_eq_mul, inv_mul_eq_div] at this
    exact (div_eq_iff μ0.ne').2 (.trans (by congr 1; exact (one_mul _).trans (max_eq_left (mod_cast pos n))) this)
  have lo := ge_of_tendsto t (h.mono fun _ h => h.2.2.1)
  refine ⟨_, X, _, pos, tendsto_atTop_mono (fun n => n.le_succ.trans (Nat.le_mul_of_pos_right _ S.pos)) Nat.hyperfilter_le_atTop,
    ⟨lo.trans_lt' (by positivity), ?_⟩, norm.mono (by linear_combination 2560 * C * lo), (HasTerms.cls conv).limit ((t.smul_const μ).congr' (h.mono fun _ h => h.2.1.symm)),
    fun z m => le_of_tendsto_of_tendsto (O.tendsto_error _ _ _ (K.centre.overSub_vanishing norm.rational.over)) (t.const_mul _) (h.mono fun _ h => h.2.2.2 z m)⟩
  rw [div_le_iff₀ μ0]
  linear_combination norm.upperLe.deg_le 0 + 32 * C * (s * R) * deg

end RankTwoForms.Hybrid.Smoothing
