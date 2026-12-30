import Gln.Reciprocity.FontaineMazur.BaseCurve.Span.Size
import Gln.Reciprocity.FontaineMazur.BaseCurve.Tail.Product

noncomputable section

open Filter Topology Real MeasureTheory MetricLattice CatZeroCone EuclideanCone FontaineMazurTheory.Weil
open scoped NNReal RealInnerProductSpace

namespace FontaineMazurTheory.FirstCurve

namespace Stairs

variable {Λ : DepthSpace} {G : Ground Λ} {P : PrimeDepths Λ} (S : Stairs G.toBundle P)
  {L : ℕ} {F F' : Finset ℕ} {M N N' : G.Sub} {s : Finset ℝ}

theorem filtOn_profileSum_sdiff (L : ℕ) (F F' : Finset ℕ) (u : ℝ) : G.FiltOn (F' : Set ℕ)ᶜ (S.profileSum L (F \ F') u) :=
  G.filtOn_copySum (fun i hi => (Finset.mem_sdiff.1 hi).2) _

theorem profileSum_sdiff_coneAdd (sub : F' ⊆ F) (L : ℕ) (u : ℝ) : S.profileSum L (F \ F') u ∔ S.profileSum L F' u = S.profileSum L F u :=
  G.copySum_sdiff sub _

variable {S} in
theorem IsSparseNet.le_relVal (net : S.IsSparseNet L (F \ F') s) (hF : IsLong L F) (sub : F' ⊆ F)
    (small : exp (-(L : ℝ) ^ 2) ≤ 1 / (L : ℝ) ^ 10) (hM : S.HoldsTails L F M) (hN : G.IsSupportedOnFactors (F' : Set ℕ) N) (u : ℝ) :
    (1 - tailShare (S.profileSum L F' u) N - 68 / L) * S.spanDim L (F \ F') ≤ relVal M (G.tensor.left N) := by
  have hL := net.two_le
  have hL' : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have ρ_nonneg := tailShare_nonneg (S.profileSum L F' u) N
  have inf_le := val_tail_inf_le (S.isGaussian_profileSum L F' u) (cutoff L) N
  generalize tailShare (S.profileSum L F' u) N = ρ at *
  rcases le_total (1 - ρ - 2 / L) 0 with neg | nonneg
  · exact (mul_nonpos_of_nonpos_of_nonneg (le_trans (by gcongr; norm_num) neg) net.pos.le).trans (relVal_nonneg ..)
  obtain ⟨a, far⟩ := ((eventually_all_finset s).2 fun b _ => (tendsto_atTop_add_const_right _ b tendsto_id).eventually <|
    S.eventually_relVal_tail_profileSum_le hL F' (cutoff L) (G.tensor.left N) u (η := exp (-cutoff L) / L) (by positivity)).exists
  have sub' := sub.trans (Finset.subset_insert 0 F)
  have key := le_relVal_sup_tail (s := s) (u := fun b => S.profileSum L (insert 0 F \ F') (a + b))
    (f := fun b => S.profileSum L F' (a + b)) (R := cutoff L) (V := cutoff L - (L : ℝ) ^ 2) (ρ := 1 - ρ - 2 / L)
    (fun _ _ => S.filtOn_profileSum_sdiff _ _ _ _) (fun _ _ => G.filtOn_copySum le_rfl _) hN
    (fun _ _ => S.isGaussian_profileSum _ _ _) (fun _ _ => S.isGaussian_profileSum _ _ _)
    (fun b _ => by
      rw [S.profileSum_sdiff_coneAdd sub']
      exact S.norm_profileSum_sq_le hL ((Finset.card_insert_le ..).trans (by simpa using hF.card_le)) _)
    (fun b hb => by
      have far := far b hb
      have : 1 / (L : ℝ) ^ 10 ≤ 1 / L := by gcongr; exact le_self_pow₀ (by linarith) (by norm_num)
      rw [relVal, id] at far
      linear_combination far + inf_le + exp (-cutoff L) * (small.trans this) +
        S.le_val_tail_profileSum hL ((Finset.card_le_card sub).trans (hF.card_le.trans (Nat.le_succ _))) u)
  simp only [S.profileSum_sdiff_coneAdd sub', sub_sub_cancel_left] at key
  rw [Finset.insert_sdiff_of_notMem _ fun h => hF.zero (sub h)] at key
  have h₁ := (relVal_triangle _ M (G.tensor.left N)).trans (add_le_add (hM.relVal_sup_le s (a + ·)) le_rfl)
  have h₂ := (mul_le_mul_of_nonneg_left (net.holdsTails a).spanDim_le (by linarith)).trans (net.le_val_sup a)
  have := net.pos
  have rest : 0 ≤ (ρ + 2 / L) * (2 / L) * S.spanDim L (F \ F') := by positivity
  simp only [tails] at h₁ h₂
  linear_combination key + h₁ + mul_le_mul_of_nonneg_left h₂ nonneg + 2 * net.card_mul_le +
    s.card * exp (-cutoff L) * small + rest

theorem relVal_sup_inf_le (hL : 2 ≤ L) (sub : F' ⊆ F) (hN : G.IsSupportedOnFactors (F' : Set ℕ) N) (hN' : G.IsSupportedOnFactors (F' : Set ℕ) N')
    (s : Finset ℝ) (a R : ℝ) {V t : ℝ} (hV : F'.card * ((L : ℝ) ^ 2 / 3) ≤ V) (ht : 0 ≤ t) :
    relVal ((s.sup fun b => tail G R (S.profileSum L F (a + b))) ⊓ G.tensor.left N) (G.tensor.left N') ≤
      s.card * exp (-R) * (exp (-t ^ 2 / (2 * V)) + exp (V / 2 + t) * relVal N N') := by
  set X := s.sup fun b => tail G R (S.profileSum L F (a + b))
  let B := fun b => tail G (R - (V / 2 + t)) (S.profileSum L (F \ F') (a + b))
  have near : relVal X (s.sup B) ≤ s.card • (exp (-R) * exp (-t ^ 2 / (2 * V))) := by
    refine (relVal_finset_sup_le_sum ..).trans <| Finset.sum_le_card_nsmul _ _ _ fun b hb =>
      (relVal_mono le_rfl (Finset.le_sup hb)).trans <|
      relVal_tail_tail_le (S.jointlyGaussian_profileSum _ _ _ _ _) (le_trans ?_ hV) ht le_rfl R
    rw [← S.norm_profileSum_sq hL F' (a + b), ← S.profileSum_sdiff_coneAdd sub]
    gcongr
    simpa [EuclideanCone.norm_def] using
      dist_coneAdd_coneAdd_le (S.profileSum L (F \ F') (a + b)) (S.profileSum L F' (a + b)) (S.profileSum L (F \ F') (a + b)) 0
  have size : val (s.sup B) ≤ s.card * (exp (-R) * exp (V / 2 + t)) := val_finset_sup_le_card_mul s fun b =>
    (val_tail_le (S.isGaussian_profileSum _ _ _) _).trans_eq (by rw [← exp_add]; congr 1; ring)
  have indep : relVal (s.sup B ⊓ G.tensor.left N) (G.tensor.left N') = val (s.sup B) * relVal N N' :=
    relVal_sup_tail_inf (fun _ _ => S.filtOn_profileSum_sdiff _ _ _ _) hN hN' _
  have h₁ : relVal (X ⊓ G.tensor.left N) (s.sup B ⊓ G.tensor.left N) ≤ relVal X (s.sup B) :=
    (relVal_inf_eq_of_le inf_le_right _).trans_le (relVal_mono inf_le_left le_rfl)
  rw [nsmul_eq_mul] at near
  linear_combination relVal_triangle (X ⊓ G.tensor.left N) (s.sup B ⊓ G.tensor.left N) (G.tensor.left N') +
    h₁ + near + indep + mul_le_mul_of_nonneg_right size (relVal_nonneg N N')

structure IsSpan (η : ℝ) (L : ℕ) (F : Finset ℕ) (X : G.Sub) : Prop where
  two_le : 2 ≤ L
  isLong : IsLong L F
  pos : 0 < val X
  degGE : X.DegGE (-(η * val X))
  holds : ∀ u, relVal (S.tails L F u) X ≤ exp (-cutoff L) / (L : ℝ) ^ 11
  least : ∀ M, S.HoldsTails L F M → relVal X M ≤ η * val X
  share : ∀ F' ⊆ F, ∀ N u, G.IsSupportedOnFactors (F' : Set ℕ) N →
    ((1 - F'.card / F.card) * (1 - tailShare (S.profileSum L F' u) N) - η) * val X ≤ relVal X (G.tensor.left N)
  density : ∀ F' ⊆ F, ∀ N N', G.IsSupportedOnFactors (F' : Set ℕ) N → G.IsSupportedOnFactors (F' : Set ℕ) N' →
    relVal (X ⊓ G.tensor.left N) (G.tensor.left N') ≤
      (η + exp (F'.card * ((L : ℝ) ^ 2 / 3) / 2 + η * (kappa L F ^ 2 / F.card)) * relVal N N') * val X

theorem eventually_density {η : ℝ} (pos : 0 < η) : ∀ᶠ L : ℕ in atTop, ∀ F s a, IsLong L F → S.IsSparseNet L F s →
    ∀ F' ⊆ F, ∀ N N', G.IsSupportedOnFactors (F' : Set ℕ) N → G.IsSupportedOnFactors (F' : Set ℕ) N' →
    relVal (S.sumOver L F s a ⊓ G.tensor.left N) (G.tensor.left N') ≤
      (η + exp (F'.card * ((L : ℝ) ^ 2 / 3) / 2 + η * (kappa L F ^ 2 / F.card)) * relVal N N') *
        val (S.sumOver L F s a) := by
  filter_upwards [eventually_pow_le_card (768 / η) 55, eventually_pow_le_card (12288 / η ^ 3) 103]
    with L big₁ big₂ F s a hF net F' sub N N' hN hN'
  have hL := net.two_le
  have hL' : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have one_le : (1 : ℝ) ≤ F.card := by exact_mod_cast hF.card_pos
  have card : (F'.card : ℝ) ≤ F.card := by gcongr
  obtain ⟨t, ht⟩ : ∃ t, t = η * F.card / (8 * (L : ℝ) ^ 46) := ⟨_, rfl⟩
  have t_pos : 0 < t := by rw [ht]; positivity
  rw [show η * (kappa L F ^ 2 / F.card) = 2 * t by rw [kappa_eq, ht]; field_simp; norm_num]
  have V_nonneg : 0 ≤ F'.card * ((L : ℝ) ^ 2 / 3) := by positivity
  have V_le : F'.card * ((L : ℝ) ^ 2 / 3) + 1 ≤ F.card * (L : ℝ) ^ 2 := by
    have : 4 ≤ (L : ℝ) ^ 2 := by nlinarith
    nlinarith
  refine (S.relVal_sup_inf_le hL (sub.trans (Finset.subset_insert 0 F)) hN hN' s a _
    (le_add_of_nonneg_right zero_le_one) t_pos.le).trans ?_
  generalize F'.card * ((L : ℝ) ^ 2 / 3) = V at *
  have size : s.card * exp (-(cutoff L - 2 / L)) ≤ 96 * (L : ℝ) ^ 9 * val (S.sumOver L F s a) := by
    linear_combination (s.card : ℝ) * exp_neg_cutoff_sub_le hL + 3 * net.card_le +
      96 * (L : ℝ) ^ 9 * (net.holdsTails a).spanDim_le
  have h₁ : 96 * (L : ℝ) ^ 9 * exp (-t ^ 2 / (2 * (V + 1))) ≤ η := by
    rw [neg_div, exp_neg, mul_inv_le_iff₀ (exp_pos _)]
    calc 96 * (L : ℝ) ^ 9 = η ^ 3 / (128 * (L : ℝ) ^ 94) * (12288 / η ^ 3 * (L : ℝ) ^ 103) := by field_simp; norm_num
      _ ≤ η ^ 3 / (128 * (L : ℝ) ^ 94) * F.card := by gcongr; exact big₂ F hF
      _ = η * (t ^ 2 / (2 * (F.card * (L : ℝ) ^ 2))) := by rw [ht]; field_simp; norm_num
      _ ≤ η * (t ^ 2 / (2 * (V + 1))) := by gcongr
      _ ≤ _ := by gcongr; linarith [add_one_le_exp (t ^ 2 / (2 * (V + 1)))]
  have h₂ : 96 * (L : ℝ) ^ 9 * exp ((V + 1) / 2 + t) ≤ exp (V / 2 + 2 * t) := by
    rw [show V / 2 + 2 * t = (t - 1 / 2) + ((V + 1) / 2 + t) by ring, exp_add (t - 1 / 2)]
    gcongr
    calc 96 * (L : ℝ) ^ 9 = η * (768 / η * (L : ℝ) ^ 55) / (8 * (L : ℝ) ^ 46) := by field_simp; norm_num
      _ ≤ t := by rw [ht]; gcongr; exact big₁ F hF
      _ ≤ _ := by linarith [add_one_le_exp (t - 1 / 2)]
  have := net.val_pos a
  have := relVal_nonneg N N'
  linear_combination (exp (-t ^ 2 / (2 * (V + 1))) + exp ((V + 1) / 2 + t) * relVal N N') * size +
    val (S.sumOver L F s a) * (h₁ + relVal N N' * h₂)

theorem eventually_exists_isSpan {η : ℝ} (pos : 0 < η) : ∀ᶠ L : ℕ in atTop, ∃ F X, S.IsSpan η L F X := by
  filter_upwards [S.eventually_exists_factors (half_pos pos), S.eventually_exists_isSparseNet,
    S.eventually_density pos, eventually_exp_neg_sq_le one_pos 10,
    (tendsto_const_div_atTop_nhds_zero_nat (204 : ℝ)).eventually_le_const pos]
    with L ⟨F, hF, linear⟩ nets density small large
  rw [one_mul] at small
  obtain ⟨s, net⟩ := (nets F hF).1
  obtain ⟨a, ha⟩ := net.exists_degGE pos
  have v_pos := net.val_pos a
  refine ⟨F, _, net.two_le, hF, v_pos, ha, net.holds a, fun M hM => (net.relVal_le a hM).trans ?_,
    fun F' sub N u hN => ?_, density F s a hF net⟩
  · gcongr; exact le_trans (by gcongr; norm_num) large
  have k_pos : (0 : ℝ) < F.card := by exact_mod_cast hF.card_pos
  have e : (1 - F'.card / F.card : ℝ) = (F \ F').card / F.card := by
    rw [Finset.cast_card_sdiff sub]; field_simp
  have t_nonneg : (0 : ℝ) ≤ (F \ F').card / F.card := by positivity
  have t_le : ((F \ F').card / F.card : ℝ) ≤ 1 := e ▸ sub_le_self _ (by positivity)
  have linear := linear (F \ F') Finset.sdiff_subset
  have key := fun h => (nets (F \ F') h).1.choose_spec.le_relVal hF sub small (net.holdsTails a) hN u
  have ρ_nonneg := tailShare_nonneg (S.profileSum L F' u) N
  have ρ_le := tailShare_le_one (S.isGaussian_profileSum L F' u) N
  have dim := net.le_spanDim a
  have ε_nonneg : (0 : ℝ) ≤ (L : ℝ)⁻¹ := by positivity
  rw [e]
  generalize ((F \ F').card / F.card : ℝ) = t, tailShare (S.profileSum L F' u) N = ρ at *
  simp only [div_eq_mul_inv _ (L : ℝ)] at key dim large
  generalize (L : ℝ)⁻¹ = ε at *
  rcases le_total (t * (1 - ρ) - η) 0 with neg | nonneg
  · exact (mul_nonpos_of_nonpos_of_nonneg neg v_pos.le).trans (relVal_nonneg ..)
  have h₁ : 0 ≤ t - η / 2 := by nlinarith
  have h₂ : 0 ≤ 1 - ρ - 68 * ε := by nlinarith
  obtain ⟨long, le⟩ := linear (by linarith)
  have h₃ : t * (1 - ρ) - η / 2 - 68 * ε ≤ (1 - ρ - 68 * ε) * (t - η / 2) := by nlinarith
  have h₄ : (1 - ρ - 68 * ε) * (t - η / 2) ≤ 1 := mul_le_one₀ (by linarith) h₁ (by linarith)
  linear_combination key long + mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left dim h₁).trans le) h₂ +
    val (S.sumOver L F s a) * (h₃ + 34 * ε * h₄ + large / 2)

end Stairs

end FontaineMazurTheory.FirstCurve
