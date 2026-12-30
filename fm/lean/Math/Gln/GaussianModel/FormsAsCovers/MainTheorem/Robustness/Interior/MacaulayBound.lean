import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Hodge.NearbyPolarisationRegularity
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.StabilityConditions.ConeSlicing

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace FormsAsCovers.Summit.Robustness.Inner
open CategoryTheory RamanujanBound RamanujanBound.Axes Finset Grand FormsAsCovers.Language Transport Transport.Frame GenericFibreTheory.Rational Hodge
open Language.Thick (coh)
open scoped ENNReal

theorem gauge_sup_eq {R V ι α : Type} [Ring R] [AddCommGroup V] [Module R V] [LinearOrder α] (ℓ : QuaternionForms.Gauge R) (f : ι ≃ α) (s : Finset ι) (U : ι → Submodule R V) (W) :
    ℓ (s.sup U) W = ∑ i ∈ s, ℓ (U i) ({j ∈ s | f j < f i}.sup U ⊔ W) := by
  classical
  induction s using induction_on_max_value f with
  | empty => simp
  | insert i s n l ih =>
    rw [sum_insert n, sup_insert, sup_comm, ℓ.sup_left, ih, add_comm, filter_insert, ite_eq_right (lt_irrefl _),
      filter_true_of_mem fun j m => (l j m).lt_of_ne (f.injective.ne (ne_of_mem_of_not_mem m n))]
    exact congrArg _ (sum_congr rfl fun j m => by rw [filter_insert, ite_eq_right (l j m).not_gt])

theorem sum_tuples {r : ℕ} (n) (i : Fin r) (c : (Fin r → ℕ) → ℝ≥0∞) :
    ∑ ν ∈ Nat.antidiagonalTuple r (n + 1), ν i * c ν = ∑ μ ∈ Nat.antidiagonalTuple r n, (μ i + 1) * c (μ + Pi.single i 1) := by
  refine (sum_of_injOn (· + Pi.single i 1) (add_left_injective _).injOn (fun μ => by simp [Nat.mem_antidiagonalTuple, sum_add_distrib]) (fun ν m k => ?_) (by simp)).symm
  obtain z | p := (ν i).eq_zero_or_pos
  · simp [z]
  obtain ⟨μ, rfl⟩ : ∃ μ : Fin r → ℕ, ν = μ + Pi.single i 1 := le_iff_exists_add'.1 fun j : Fin r => by
    rw [Pi.single_apply]; split; exacts [‹j = i› ▸ p, zero_le]
  exact (k ⟨μ, by simpa [Nat.mem_antidiagonalTuple, sum_add_distrib] using m, rfl⟩).elim

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r : ℕ}
  {𝔸 : Axes 𝒜 r} {R : Type} [Ring R] [BigLength R] {a g p : G} {n : ℕ}

theorem macaulay {ε} {N : GrMod 𝒜 (ModuleCat.{0} R)} (W : ∀ b, Submodule R (N.obj b)) (stable : ∀ b c s, (W b).map (N.act b c s).hom ≤ W c)
    (gen : ∀ k ≤ n, homol 𝔸 N (r + 1) (a + k • 𝔸.h + 𝔸.h) ≤ ε) :
    (n + 1) * ParametrisedFamilies.gauge R ⊤ (W (a + n • 𝔸.h + 𝔸.h)) ≤ (n + (r + 1)) * ParametrisedFamilies.gauge R ⊤ (W (a + n • 𝔸.h)) + (n + 1) * ((r + 2) ^ (n + 1) * ε) := by
  let U b (μ : Fin (r + 1) → ℕ) := (N.act a b (∏ i, 𝔸.cen i ^ μ i).1).hom.range
  have next b i μ : (U b μ).map (N.act b (b + 𝔸.h) (𝔸.x i)).hom = U _ (μ + Pi.single i 1) := by
    have : ∏ j, 𝔸.cen j ^ (μ + Pi.single i 1 : _ → ℕ) j = 𝔸.cen i * ∏ j, 𝔸.cen j ^ μ j := by
      simp only [Pi.add_apply, pow_add, prod_mul_distrib]; simp [Pi.single_apply, mul_comm]
    rw [← LinearMap.range_comp, ← ModuleCat.hom_comp, N.act_comp' (by simpa using 𝔸.mem i)]; unfold U; rw [this]; rfl
  have mem {k μ} (i : Fin (r + 1)) (m : μ ∈ Nat.antidiagonalTuple _ k) : μ + Pi.single i 1 ∈ Nat.antidiagonalTuple _ (k + 1) := by
    simpa [Nat.mem_antidiagonalTuple, sum_add_distrib] using m
  have full k (l : k ≤ n + 1) : ParametrisedFamilies.gauge R ⊤ ((Nat.antidiagonalTuple _ k).sup (U (a + k • 𝔸.h))) ≤ (r + 2) ^ k * ε := by
    induction k with
    | zero => rw [zero_smul, add_zero]; simp only [U, Nat.antidiagonalTuple_zero_right, sup_singleton, Pi.zero_apply, pow_zero, prod_const_one]; simp
    | succ k ih =>
      rw [succ_nsmul, ← add_assoc]
      refine (gauge_next_row_le (W := (Nat.antidiagonalTuple _ k).sup (U _)) fun i => Finset.sup_le fun μ m =>
        Submodule.map_le_iff_le_comap.1 ((next ..).trans_le (le_sup (mem i m)))).trans ((add_le_add (mul_le_mul_right (ih (by omega)) _)
        ((gen k (by omega)).trans (le_mul_of_one_le_left' (one_le_pow₀ (n := k) (a := (r + 2 : ℝ≥0∞)) (le_add_left one_le_two))))).trans_eq (by ring))
  specialize full _ le_rfl
  rw [succ_nsmul, ← add_assoc] at full
  generalize a + n • 𝔸.h = b at full ⊢
  grw [(ParametrisedFamilies.gauge R).triangle ⊤ ((Nat.antidiagonalTuple _ (n + 1)).sup (U (b + 𝔸.h))), full, mul_add, add_comm]
  refine add_le_add_left ?_ _
  grw [← (ParametrisedFamilies.gauge R).mono_left (le_top (a := (Nat.antidiagonalTuple _ n).sup (U b))), gauge_sup_eq _ toLex, gauge_sup_eq _ toLex, mul_sum, mul_sum]
  rw [sum_congr rfl fun ν m => by rw [← Nat.cast_add_one, ← congrArg Nat.cast (Nat.mem_antidiagonalTuple.1 m), Nat.cast_sum, sum_mul], sum_comm]
  simp only [sum_tuples]
  refine sum_comm.trans_le (sum_le_sum fun μ m => ?_)
  rw [show (n + (r + 1) : ℝ≥0∞) = ∑ i, (μ i + 1 : ℝ≥0∞) by simp [sum_add_distrib, ← Nat.mem_antidiagonalTuple.1 m], sum_mul]
  refine sum_le_sum fun i _ => mul_le_mul_right ?_ _
  rw [← next, QuaternionForms.Gauge.map_left]
  refine (ParametrisedFamilies.gauge R).anti_right (sup_le (Finset.sup_le fun ν k => Submodule.map_le_iff_le_comap.1 ?_) (Submodule.map_le_iff_le_comap.1 (le_sup_of_le_right (stable _ _ _))))
  exact le_sup_of_le_left ((next ..).trans_le (le_sup (mem_filter.2 ⟨mem i (mem_filter.1 k).1, add_lt_add_left (mem_filter.1 k).2 (toLex (Pi.single i 1))⟩)))

theorem gauge_coker {M N : GrMod 𝒜 (Spaces R)} (u : M ⟶ N) (a) :
    ParametrisedFamilies.gauge R ⊤ (((rowModuleFunctor R 𝒜).map u).app a).hom.range = .ofReal (len (N.obj a) - rank (u.app a)) := eq_ofReal_sub (rank_nonneg _) <| by
  rw [← gauge_top, ← erank_points, erank_eq, add_comm]; exact (ParametrisedFamilies.gauge R).add_of_le le_top bot_le

variable [Module ℝ G] {A : Rich 𝔸} {M : 𝔸.Mod R} {K k ξ : ℝ}

theorem cost_length_coh_zero_le (nef : p ∈ A.nef) (one : size p M ≤ 1) (d : Dom A (k • p) a) : len ((coh 0 M).obj a) ≤ cost r k :=
  (len_le_row ..).trans ((row_le nef d M).trans (mul_le_of_le_one_right (cost_twist_constant_pos ..).le one))

def slack (r n : ℕ) : ℝ := 2 + (r + 2) ^ (n + 1) * (2 ^ (r + 1) * (r + 2))

variable {ε : ℝ} (am : IsAmple A p) (reg : ∀ ⦃a⦄, Dom A (K • p) a → irreg M a ≤ ε) (one : size p M ≤ 1) (d : Dom A (k • p) a) (wide : k + (r + 2) ≤ K) (l : ξ ≤ 1)
  (e : Dom A (ξ • p) g)
include am reg one d wide l e

theorem abs_len_le (pos : 0 ≤ ξ) : |len ((coh 0 M).obj (a + g)) - len ((coh 0 M).obj a)| ≤ cost r k * slope r * ξ + 2 * ε := by
  have := cost_twist_constant_pos r k; have := slope_pos r; have := r.cast_nonneg (α := ℝ)
  have chi {a x} (d : Dom A (x • p) a) (l : x ≤ K) := abs_le.1 ((abs_chi_le M a).trans (reg (d.of_le am.nef l)))
  have t := abs_tw_le am (chi_additive 𝔸 R a) (cost_twist_constant_pos r k).le (fun X => (abs_chi_le_row X a).trans (row_le am.nef d X)) pos l e M
  grw [one, chi_shift, abs_le] at t
  rw [abs_le]; constructor <;> linarith [chi d (by linarith), chi (x := k + ξ) ((d.add e).congr (by module) rfl) (by linarith)]

theorem macaulay_rank_bound (pos : 0 < ξ) {N : ℕ} (big : 1 / ξ ≤ N) (step : IsAmple A g) {Z} (u : Z ⟶ coh 0 M) :
    rank (u.app a) ≤ rank (u.app (a + g)) + cost r k * (slope r + r) * ξ + slack r N * ε := by
  obtain ⟨n, le, lo, hi⟩ : ∃ n ≤ N, n * ξ ≤ 1 ∧ 1 ≤ (n + 1) * ξ :=
    ⟨⌊1 / ξ⌋₊, Nat.floor_le_of_le big, (le_div_iff₀ pos).1 (Nat.floor_le (by positivity)), (div_le_iff₀ pos).1 (Nat.lt_floor_add_one _).le⟩
  have r0 := r.cast_nonneg (α := ℝ)
  have ε0 := (irreg_nonneg ..).trans (reg (d.of_le am.nef (by linarith)))
  have key := macaulay (𝔸 := step.axes) (a := a - n • g) (n := n) (ε := .ofReal (2 ^ (r + 1) * ((r + 2) * ε))) (fun b => (((rowModuleFunctor R 𝒜).map u).app b).hom.range)
    (by rintro b c s _ ⟨_, ⟨v, rfl⟩, rfl⟩; exact ⟨_, congr($(((rowModuleFunctor R 𝒜).map u).comm b c s) v)⟩) fun j m => by
      refine le_of_eq_of_le (congrArg _ (by rw [IsAmple.axes_h]; module)) ((homology_le_koszulDefect (c := a + (j - n - r : ℝ) • g) (r + 1)).trans (ENNReal.ofReal_le_ofReal ?_))
      refine (Ranks.defect_coh_le_sum_irreg M).trans (mul_le_mul_of_nonneg_left ((sum_le_card_nsmul _ _ ε fun i k => reg ?_).trans (by simp)) (by simp))
      replace k : (i : ℝ) ≤ r + 1 := mod_cast mem_range_succ_iff.1 k
      have x := Dom.of_abs (x := j - n - r + i) (y := n + r + 1) step.nef (abs_le.2 (by
        constructor <;> linarith [j.cast_nonneg (α := ℝ), i.cast_nonneg (α := ℝ), Nat.cast_le (α := ℝ).2 m]))
      have y := d.add ((e.smul (by positivity)).trans x)
      rw [smul_smul, ← add_smul] at y
      exact (y.of_le (y := K) am.nef (by nlinarith)).congr rfl (by rw [IsAmple.axes_h]; module)
  rw [IsAmple.axes_h, sub_add_cancel, gauge_coker, gauge_coker] at key
  replace key := ENNReal.toReal_le_add key (by finiteness) (by finiteness)
  simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal (sub_nonneg.2 (rank_le_tgt _))] at key
  rw [ENNReal.toReal_ofReal (by positivity)] at key
  norm_cast at key; push_cast at key
  have : (n + 1) * (len ((coh 0 M).obj (a + g)) - rank (u.app (a + g))) ≤ (n + 1) * (len ((coh 0 M).obj a) - rank (u.app a) + cost r k * r * ξ + (slack r n - 2) * ε) := by
    unfold slack
    linear_combination key + (r : ℝ) * cost_length_coh_zero_le am.nef one d + (r : ℝ) * rank_nonneg (u.app a) + mul_le_mul_of_nonneg_left hi (mul_nonneg r0 (cost_twist_constant_pos r k).le)
  linarith [le_of_mul_le_mul_left this (by positivity), abs_le.1 (abs_len_le am reg one d wide l e pos.le),
    show slack r n * ε ≤ slack r N * ε by unfold slack; gcongr; linarith]

end FormsAsCovers.Summit.Robustness.Inner
