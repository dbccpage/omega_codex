import Gln.GaussianModel.RankTwo.Algebraicity.Defs
import Gln.GaussianModel.MaassForms.RemoteFields.DeFinetti.Marginals
import Gln.GaussianModel.Foundations.Nullstellensatz.Spins.Limit

noncomputable section
namespace RankTwoForms.Algebraicity₂.DeFinettiTheory
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Nullstellensatz GaussianFoundations.Nullstellensatz.DeFinettiTheory Maass GaussianFoundations.Flag Finset Filter Topology
open Remote.DeFinettiTheory (System)

variable {K L : Lin} [Tensor K] [Tensor L] {P : Spins} {s a δ θ : ℝ} {u : Finset ℕ → ℕ → RankOneConstantFlag K}

def weight (δ : ℝ) : ℕ → ℝ
  | 0 => 1
  | j + 1 => δ * (1 + δ) ^ j

theorem weight_pos (p : 0 < δ) (j) : 0 < weight δ j := by cases j <;> simp only [weight] <;> positivity

theorem sum_weight (δ : ℝ) (n) : ∑ j ∈ range (n + 1), weight δ j = (1 + δ) ^ n := by
  induction n with
  | zero => simp [weight]
  | succ n ih => rw [sum_range_succ, ih, weight]; ring

theorem thresholds_symm (h : ∀ m, Thresholds P s m u) (π : Equiv.Perm ℕ) (A j t) : perm (P.move π) (u A j t) = u (A.image π) j t := by
  obtain ⟨m, l⟩ := (A ∪ A.image π).exists_nat_subset_range
  rw [union_subset_iff] at l
  obtain ⟨k, e⟩ := Equiv.Perm.exists_extending_pair (fun i : A => (⟨i, mem_range.1 (l.1 i.2)⟩ : Fin m))
    (fun i => ⟨π i, mem_range.1 (l.2 (mem_image_of_mem _ i.2))⟩) (fun _ _ => by simp) fun _ _ => by simp
  replace e i (m : i ∈ A) : Spins.ofFin k i = π i := (Spins.ofFin_val ..).trans (congrArg Fin.val (e ⟨i, m⟩))
  rw [← P.on_congr ((h m).on j t l.1) e, (h m).symm j t (fun _ => Spins.ofFin_of_le k) l.1, image_congr e]

theorem exists_thresholds [Complete K] (e : SitedFieldEmbedding K L) {u : ℕ → Finset ℕ → ℕ → RankOneConstantFlag K} (h : ∀ m, Thresholds P s m (u m)) :
    ∃ v : Finset ℕ → ℕ → RankOneConstantFlag (FieldUltrapower (hyperfilter ℕ) K), (∀ m, Thresholds P s m v) ∧ ∀ A j Z,
      Tendsto (fun m => (img e.toEmb (u m A j)).meanOn Z) (hyperfilter ℕ) (𝓝 ((img (e.upow _).toEmb (v A j)).meanOn (udiag _ L Z))) := by
  have ev (A : Finset ℕ) : ∀ᶠ m in hyperfilter ℕ, A ⊆ range m := (tendsto_finset_range.eventually_ge_atTop A).filter_mono Nat.hyperfilter_le_atTop
  let w A j m : RankOneConstantFlag K := if A ⊆ range m then u m A j else ind ⊥
  have o (A : Finset ℕ) j m : ∀ t, On (P.sites A) (w A j m t) := by
    unfold w; split_ifs with l; exacts [((h m).on j · l), (isLat_class _).ind (Class.bot _)]
  have sc A j m : (w A j m).LawSupportedIn (.Icc 0 1) := by unfold w; split_ifs with l; exacts [(h m).scoresIn j l, Shadow.lawSupportedIn_ind _]
  choose v l using fun (A : Finset ℕ) j => (FieldUltraproduct.ultra (hyperfilter ℕ) fun _ => K).exists_flagLim (P.countable_sites A) (o A j) (sc A j)
  refine ⟨v, fun n => ⟨fun j t _ => (l ..).on (.of_forall (o _ j)) t, fun j _ => (l ..).lawSupportedIn_limit (.of_forall (sc _ j)), fun {A} j _ => ?_,
    fun {A i} j _ => ?_, fun {A i} j _ => ?_, fun {π A} j t f _ => ?_⟩, fun A j Z => ?_⟩
  · exact tendsto_nhds_unique (l A j).mean (tendsto_nhds_of_eventually_eq ((ev A).mono fun m l => by simp [w, l, (h m).mean]))
  · exact (l ..).le (l ..) ((ev (insert i A)).mono fun m l => by simp [w, l, (insert_subset_iff.1 l).2, (h m).le_insert])
  · exact (l ..).le (l ..) ((ev (insert i A)).mono fun m l => by simp [w, l, (insert_subset_iff.1 l).2, (h m).insert_le])
  · refine congrArg (· t) (((l A j).perm (P.move π)).unique (l ..) ?_)
    filter_upwards [ev A, ev (A.image π), ev (range n)] with m a b c
    ext t; simp [w, a, b, (h m).symm j t (fun i l => f i ((range_subset_range.1 c).trans l)) a]
  exact (((l A j).fEmb (FieldUltraproduct.ultra _ fun _ => L) fun _ => e).meanOn (Families.supported_const Z)).congr' ((ev A).mono fun m l => by simp [w, l])

variable [Complete K] [Complete L]

theorem exists_system (e : SitedFieldEmbedding K L) (h : ∀ m, Thresholds P s m u) (a0 : 0 < a) (δ0 : 0 < δ) (sum : a * (1 + δ * s) = 1) (s0 : 1 / 2 ≤ s) (s1 : s ≤ 1) :
    ∃ σ, System e P (a * (1 + δ)) a⁻¹ σ ∧ ∀ A Z, ∑ j ∈ range (#A + 1), a ^ #A * weight δ j * (img e.toEmb (u A j)).meanOn Z ≤ (σ A).meanOn Z := by
  choose m sub using fun A : Finset ℕ => A.exists_nat_subset_range
  have w0 := weight_pos δ0
  have b1 : 1 ≤ a * (1 + δ) := by nlinarith [mul_pos a0 δ0]
  have bc : a * (1 + δ) ≤ a⁻¹ := by
    rw [← eq_inv_of_mul_eq_one_right sum, ← le_inv_mul_iff₀ a0, ← eq_inv_of_mul_eq_one_right sum]; nlinarith [sq_nonneg (δ * s)]
  let w (A : Finset ℕ) j := a ^ #A * weight δ j
  let d (A : Finset ℕ) := Nullstellensatz.mix (range (#A + 1)) (w A) fun j => img e.toEmb (u A j)
  let σ (A : Finset ℕ) := Shadow.ofMix .univ (range (#A + 1)) (w A) fun j => img e.toEmb (u A j)
  have sc A j := (h _).scoresIn j (sub A)
  have T (A : Finset ℕ) : Nullstellensatz.Terms (range (#A + 1)) (w A) (u A) 0 1 := ⟨fun j _ => by have := w0 j; positivity, fun j _ => sc A j⟩
  have sup A : Nullstellensatz.Supermodular (d A) _ _ := ((T A).map _).supermodular
  have spec (A : Finset ℕ) := Shadow.ofMix_spec (T := .univ) (U := P.sites ↑A) ((T A).map (.ofEmb e.toEmb)) fun j _ t => e.on ((h _).on j t (sub A))
  simp only [Set.univ_union, Set.univ_inter] at spec
  have sh A : IsShadow (On .univ ·) (d A) (σ A) := (spec A).1
  have le {c A B} (c0 : 0 ≤ c) (l : ∀ X Y, X ≤ Y → d A Y - d A X ≤ c * (d B Y - d B X)) : σ A ≤ c • σ B :=
    (sh A).mono ((sh B).smul (isLat_class _) (sup B).bot c0) (isLat_class _) (sup A) (by simpa only [mul_sub] using l)
  refine ⟨σ, ⟨⟨b1, b1.trans bc⟩, fun A => ⟨(spec A).2, ⟨_, by simpa using (sh A).lawSupportedIn_of_supermodular (isLat_class _) (sup A)⟩, (sh A).mean.trans ?_⟩,
    fun A => ⟨_, (Shadow.ofMix_img e (T A)).symm⟩, fun π A => ?_, fun {v A} n => ?_⟩, fun A Z => (sh A).le (on_univ Z)⟩
  · simp only [d, Nullstellensatz.mix, meanOn_top, (Map.isEmb_ofEmb _).mean, (h _).mean _ (sub A), mul_sum]
    rw [sum_comm' (t' := range (#A + 1)) (s' := fun i => range (i + 1)) (by clear * -; grind)]
    refine Eq.trans ?_ ((congrArg (· ^ #A) (show a * (s * (1 + δ) + (1 - s)) = 1 by linarith)).trans (one_pow _))
    simp only [mul_pow a, add_pow (s * _), mul_sum _ _ (a ^ #A)]
    exact sum_congr rfl fun i _ => by rw [← sum_mul, ← mul_sum, sum_weight, mul_pow]; ring
  · refine (sh _).unique ((sh A).map (Map.isEmb_ofEmb _) (fun Y => iff_of_true (on_univ _) ⟨perm (P.move π)⁻¹ Y, on_univ _, by simp⟩) fun X => ?_)
    simp only [d, w, Nullstellensatz.mix, card_image_of_injective _ π.injective]
    refine sum_congr rfl fun j _ => ?_
    rw [show img e.toEmb (u (A.image π) j) = img (perm (P.move π)) (img e.toEmb (u A j)) from GaussianFoundations.Flag.ext fun t => by simp [← thresholds_symm h],
      (Map.isEmb_ofEmb _).meanOn]
  have one A : u A 0 = const 1 := eq_of_le_of_mean_le
    (fun t => by dsimp only; rw [const_apply]; split_ifs with l; exacts [le_top, ((lawSupportedIn_Icc_iff.1 (sc A 0)).2 t (not_le.1 l)).le])
    (by simpa [(h _).mean _ (sub A), Nat.range_succ_eq_Icc_zero, ← mul_rotate _ _ ((1 - s) ^ _), mul_comm, mul_left_comm] using (add_pow s (1 - s) #A).le)
  have k {X Y} (l : X ≤ Y) : a * (d A Y - d A X) ≤ d (insert v A) Y - d (insert v A) X ∧ d (insert v A) Y - d (insert v A) X ≤ a * (1 + δ) * (d A Y - d A X) := by
    let D A j := (img e.toEmb (u A j)).meanOn Y - (img e.toEmb (u A j)).meanOn X
    have q A : d A Y - d A X = a ^ #A * ∑ j ∈ range (#A + 1), weight δ j * D A j := by
      simp only [d, w, D, Nullstellensatz.mix, ← sum_sub_distrib, ← mul_sub, mul_sum, mul_assoc]
    have mono {A B i j} (k : u A i ≤ u B j) : D A i ≤ D B j := Shadow.meanOn_sub_mono (Flag.map_mono (.ofEmb e.toEmb) k) l
    simp only [q, card_insert_of_notMem n, pow_succ', mul_assoc, mul_left_comm (1 + δ)]
    constructor <;> gcongr a * (_ * ?_)
    · rw [sum_range_succ _ (_ + 1)]
      exact le_add_of_le_of_nonneg (sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (mono ((h _).le_insert j (sub _))) (w0 j).le)
        (mul_nonneg (w0 _).le (by simpa [D] using (supermodular_meanOn ((sc (insert v A) (#A + 1)).map (.ofEmb e.toEmb))).ge l))
    rw [sum_range_succ']
    refine (add_le_add (sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (mono ((h _).insert_le j (sub _))) (w0 _).le)
      (mul_le_mul_of_nonneg_left (mono ((one _).trans (one A).symm).le) (w0 _).le)).trans_eq ?_
    simp only [sum_range_succ', weight, pow_succ', mul_assoc, mul_left_comm δ (1 + δ), ← mul_sum]; ring
  have pos A {X Y} (l : X ≤ Y) : 0 ≤ d A Y - d A X := by simpa using (sup A).ge l
  exact ⟨le (by positivity) fun _ _ l => (k l).2, by positivity, le (by positivity) fun _ _ l => (k l).2.trans (mul_le_mul_of_nonneg_right bc (pos _ l)),
    le (by positivity) fun _ _ l => (le_inv_mul_iff₀ a0).2 (k l).1⟩

end RankTwoForms.Algebraicity₂.DeFinettiTheory
