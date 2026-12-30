import Gln.GaussianModel.Foundations.Nullstellensatz.DeFinetti.TypeSpace

noncomputable section
namespace GaussianFoundations.Nullstellensatz.DeFinettiTheory
open Galois Equiv GaussianFoundations.Flag Real Finset

variable {P : Shape} {K : Lin} [Tensor K] {q : ℝ} {R : Set Site} {s : RankOneConstantFlag K}

theorem Pos.exists_layers (h : Pos s) (l : 1 < q) : ∃ (ι : Type) (_ : Fintype ι) (Q : ι → Subquot K Unit) (c : ι → ℝ),
    (∀ p, 0 < c p ∧ (Q p).bot = s (c p) ∧ (Q p).top = s (c p / q)) ∧ ∀ d : K.Sub Unit → ℝ, ∑ p, (d (Q p).top - d (Q p).bot) = d ⊤ - d ⊥ ∧
      (d ⊤ = 0 → d ⊥ = 0 → (∀ t, 0 ≤ d (s t)) → 0 ≤ ∑ p, log (c p) * (d (Q p).top - d (Q p).bot)) := by
  classical
  obtain ⟨a, a0, b, h⟩ := h; rw [lawSupportedIn_Icc_iff] at h
  obtain ⟨n, big⟩ := pow_unbounded_of_one_lt (b / a) l
  have bot := h.2 (a * q ^ n) ((div_lt_iff₀' a0).1 big)
  have le p : a * q ^ p ≤ a * q ^ (p + 1) := by gcongr; exacts [l.le, by simp]
  let F := {p ∈ range n | s (a * q ^ (p + 1)) ≠ s (a * q ^ p)}
  have e (w : ℕ → ℝ) (d : K.Sub Unit → ℝ) : ∑ p : F, w p * (d (s (a * q ^ p.1)) - d (s (a * q ^ (p.1 + 1)))) =
      ∑ p ∈ range n, w p * (d (s (a * q ^ p)) - d (s (a * q ^ (p + 1)))) :=
    (sum_coe_sort F fun p => w p * (d (s (a * q ^ p)) - d (s (a * q ^ (p + 1))))).trans (sum_filter_of_ne fun p _ n e => by simp [e] at n)
  refine ⟨F, inferInstance, fun p => ⟨_, _, (s.antitone (le p)).lt_of_ne (mem_filter.1 p.2).2⟩, fun p => a * q ^ (p.1 + 1),
    fun p => ⟨by positivity, rfl, congrArg s (by field_simp; ring)⟩, fun d => ⟨?_, fun d1 d0 pos => ?_⟩⟩
  · simpa only [one_mul, sum_range_sub' fun p => d (s (a * q ^ p)), bot, pow_zero, mul_one, h.1] using e (fun _ => 1) d
  refine le_trans ?_ (e (fun p => log (a * q ^ (p + 1))) d).ge
  suffices ∀ n, -(log (a * q ^ n) * d (s (a * q ^ n))) ≤ ∑ p ∈ range n, log (a * q ^ (p + 1)) * (d (s (a * q ^ p)) - d (s (a * q ^ (p + 1)))) by
    simpa [bot, d0] using this n
  intro n
  induction n with
  | zero => simp [h.1, d1]
  | succ n ih => rw [sum_range_succ]; nlinarith [pos (a * q ^ n), log_le_log (by positivity) (le n)]

variable [Complete K] [FlatTheory]

theorem exists_quotients (rich : Rich K) (r : R.Countable) (d : Disjoint R (P.sites {0})) (pos : Pos s) (os : ∀ t, On R (s t)) {z : Option ℕ → RankOneConstantFlag K}
    (oz : ∀ o t, On (R ∪ P.sites (.Iio (o.getD 0))) (z o t)) (lo : ∀ o, (2 * P.lo o) • s ≤ z o) (hi : ∀ o, 0 ≤ P.hi o ∧ z o ≤ P.hi o • s)
    (rel : ∀ {o o' c}, P.Rel o o' c → z o ≤ c • z o') (sh : IsShadow (On (P.sites {0})ᶜ ·) (z (some 1)).meanOn s) (q1 : 1 < q) (q2 : q ≤ 2) :
    ∃ (E : (Model P K → ℝ) →ₗ[ℝ] ℝ) (B : Option ℕ → ℝ), Monotone E ∧ E 1 ∈ Set.Icc s.mean (q * s.mean) ∧
      (∀ o, E (fun M => (M.y o).mean) = (z o).mean) ∧ (∀ o, E (fun M => entropy (M.y o)) = entropy (z o) + B o) ∧
      (∀ o o' (g : Perm Site), (∀ s ∈ R, g s = s) → cross (z o) (img (perm g) (z o')) - B o ≤ E fun M => cross (M.y o) (img (perm g) (M.y o'))) ∧
      (∀ o (C : RankOneConstantFlag K), (∀ t, On Rᶜ (C t)) → pair (z o) C ≤ E fun M => pair (M.y o) (img M.i.toEmb C)) ∧
      ∀ o o', (z o).mean = (z o').mean → (∀ t, (z o).meanOn (s t) ≤ (z o').meanOn (s t)) → B o ≤ B o' := by
  obtain ⟨ι, _, Q, c, h, sum⟩ := pos.exists_layers q1
  choose c0 bot top using h
  have q0 := one_pos.trans q1
  have p i := (nonempty_piece rich (FlatTheory.refl K) r (Q i) (bot i ▸ os _) (top i ▸ os _)).some
  have rχ i X : (Q i).size * rk ((p i).χ X) = rk (X ⊓ (Q i).top) - rk (X ⊓ (Q i).bot) := by simpa using (p i).rk_χ X
  have G : Grades univ (fun i => (Q i).size) fun i => (p i).χ :=
    ⟨fun i => (Q i).size_pos.le, fun X => by simp only [rχ, (sum fun Z => rk (X ⊓ Z)).1]; simp⟩
  have ss i : ((c i)⁻¹ • s.map (p i).χ).LawSupportedIn (.Icc q⁻¹ 1) := by
    suffices (s.map (p i).χ).LawSupportedIn (.Icc (c i / q) (c i)) by simpa [div_eq_mul_inv, (c0 i).ne'] using lawSupportedIn_const_smul this (inv_pos.2 (c0 i)).le
    refine lawSupportedIn_Icc_iff.2 ⟨eq_of_le_of_rk_le le_top (le_of_mul_le_mul_left ?_ (Q i).size_pos), fun t l => ?_⟩
    · rw [Flag.map_apply, rχ, ← top, inf_eq_right.2 (Q i).lt.le]; simp [Subquot.size]
    · have l := bot i ▸ s.antitone l.le
      simpa [inf_eq_left.2 l, inf_eq_left.2 (l.trans (Q i).lt.le), (Q i).size_pos.ne'] using rχ i (s t)
  have comm i (a : ℝ) (y : RankOneConstantFlag K) : (c i)⁻¹ • (a • y).map (p i).χ = a • (c i)⁻¹ • y.map (p i).χ := by
    rw [Flag.map_smul]; simp only [Flag.smul_def, comp_comp, mul_left_comm]
  have mono i {y w : RankOneConstantFlag K} (l : y ≤ w) := smul_mono (c i)⁻¹ (Flag.map_mono (p i).χ l)
  have pz o : Pos (z o) := let ⟨a, a0, _, k⟩ := pos; have := P.pos o
    ⟨2 * P.lo o * a, by positivity, _, lawSupportedIn_of_le_of_le (lawSupportedIn_const_smul k (by positivity)) (lawSupportedIn_const_smul k (hi o).1) (lo o) (hi o).2⟩
  let M i : Model P K := by
    let y o := (c i)⁻¹ • (z o).map (p i).χ
    refine ⟨(p i).N, (p i).i, (p i).flat, y, (y ·), fun o _ _ l => ⟨(y o).antitone l.le, (y o).antitone l.le⟩,
      fun o => In.smul (y := (z o).map (p i).χ) (fun t => (p i).on (oz o t)) (isLat_class (On _)) _, fun o => ?_,
      fun k => (mono i (rel k)).trans (comm ..).le, fun Y off => ?_⟩
    · have := P.pos o
      refine (lawSupportedIn_of_le_of_le (lawSupportedIn_const_smul (ss i) (by positivity)) (lawSupportedIn_const_smul (ss i) (hi o).1) ((comm ..).ge.trans (mono i (lo o)))
        ((mono i (hi o).2).trans (comm ..).le)).mono (Set.Icc_subset_Icc ?_ (by simp))
      rw [le_mul_inv_iff₀ q0]; nlinarith
    rw [← pair_ind, pair_smul_left _ _ (inv_pos.2 (c0 i)).le, pair_ind, inv_mul_le_iff₀ (c0 i)]
    refine (p i).meanOn_le (P.countable_sites _) d (by simpa [show Set.Iio 1 = {0} by grind] using oz (some 1)) (fun Z o l _ => ?_) off
    rw [weight_unit, weight_unit]; rw [bot] at l ⊢
    linarith [sh.le o, sh.eq (c i), Shadow.meanOn_sub_le_mul (y := s) (s := c i) l fun t k => inf_le_of_left_le (s.antitone k.le)]
  obtain ⟨E, e⟩ : ∃ E : (Model P K → ℝ) →ₗ[ℝ] ℝ, ∀ f, E f = ∑ i, (Q i).size * (c i * f (M i)) :=
    ⟨∑ i, (Q i).size • c i • LinearMap.proj (M i), by simp⟩
  have e₁ i (y : RankOneConstantFlag K) : c i * ((c i)⁻¹ • y.map (p i).χ).mean = (y.map (p i).χ).mean := by
    rw [mean_smul _ (inv_pos.2 (c0 i)).le, mul_inv_cancel_left₀ (c0 i).ne']
  have e₂ i {y w : RankOneConstantFlag (p i).N} (h : Pos y) (k : Pos w) : c i * cross ((c i)⁻¹ • y) ((c i)⁻¹ • w) = cross y w - log (c i) * y.mean := by
    rw [k.cross_smul h (inv_pos.2 (c0 i)), mul_inv_cancel_left₀ (c0 i).ne', log_inv]; ring
  have le {f g : ι → ℝ} (l : ∀ i, f i ≤ g i) := sum_le_sum (s := univ) fun i _ => mul_le_mul_of_nonneg_left (l i) (Q i).size_pos.le
  refine ⟨E, fun o => ∑ i, (Q i).size * (log (c i) * ((z o).map (p i).χ).mean), fun f g l => ?_, ⟨?_, ?_⟩, fun o => ?_, fun o => ?_,
    fun o o' g f => ?_, fun o C k => ?_, fun o o' m k => ?_⟩
  · rw [e, e]; exact le fun i => mul_le_mul_of_nonneg_left (l _) (c0 i).le
  · rw [e, ← G.mean]; exact le fun i => (e₁ i s).ge.trans (mul_le_mul_of_nonneg_left (by simpa using (ss i).mean_mem.2) (c0 i).le)
  · rw [e, ← G.mean, mul_sum]; simp only [← e₁ _ s, mul_left_comm q]
    exact le fun i => mul_le_mul_of_nonneg_left ((inv_le_iff_one_le_mul₀' q0).1 (by simpa using (ss i).mean_mem.1)) (c0 i).le
  · rw [e, ← G.mean]; exact sum_congr rfl fun i _ => congrArg _ (e₁ i _)
  · rw [e, entropy, ← G.integral _ ((pz o).isWeight.choose_spec.integrable continuous_negMulLog), ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    have : c i * cross ((M i).y o) ((M i).y o) = _ := e₂ i ((pz o).map _) ((pz o).map _)
    simp only [cross_self, entropy] at this ⊢; linear_combination -(Q i).size * this
  · have k := (pz o').map (.ofEmb (perm g))
    rw [e, k.cross_eq, sub_le_iff_le_add, ← sum_add_distrib]; simp only [← mul_add]
    refine (G.pair_le ..).trans (le fun i => ?_)
    have : img (perm g) ((M i).y o') = (c i)⁻¹ • (img (perm g) (z o')).map (p i).χ :=
      (Flag.map_smul ..).trans (congrArg _ (Flag.ext fun t => ((p i).χ_perm _ f).symm))
    rw [this, ← k.logFlag_map, ← (k.map _).cross_eq, ← sub_le_iff_le_add]; exact (e₂ i ((pz o).map _) (k.map _)).ge
  · rw [e]; refine (G.pair_le ..).trans (le fun i => ?_)
    have : C.map (p i).χ = img (p i).i.toEmb C := Flag.ext fun t => ((p i).off (k t)).trans ((p i).const _)
    rw [this, ← inv_mul_le_iff₀ (c0 i)]; exact (pair_smul_left _ _ (inv_pos.2 (c0 i)).le).ge
  simp only [mul_left_comm (Q _).size, mean_map_eq (rχ _)]
  rw [← sub_nonneg, ← sum_sub_distrib]
  exact ((sum fun X => (z o').meanOn X - (z o).meanOn X).2 (by simp [m]) (by simp) (by simpa using k)).trans_eq (sum_congr rfl fun _ _ => by ring)

end GaussianFoundations.Nullstellensatz.DeFinettiTheory
