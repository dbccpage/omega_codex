import Gln.GaussianModel.SteinbergForms.Local.Kummer.TorsionMatrixInvertible
import Gln.GaussianModel.SteinbergForms.Local.MatrixTests.TestProperties

noncomputable section

namespace SteinbergForms.Local.Kummer

open GaussianFoundations Maass RankTwoForms ValuedField SteinbergRankThree SteinbergRankThree.Half Filter Matrix Topology MeasureTheory
open SteinbergRankThree.Datum (ℓ)
open SteinbergForms.Leaf (Roots Shtuka)

variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {n : ℕ} {O : Set (Shtuka Cl n)} {τ : Shtuka Cl n → ℝ}

theorem semi_indicator (bounds : ∀ z ∈ O, τ z ∈ Set.Icc 0 1) (semi : ∀ z ∈ O, ∀ s < τ z, ∀ᶠ y in near z, y ∈ O ∧ s < τ y) : Semi (O.indicator τ) := by
  have p := Set.indicator_nonneg fun z m => (bounds z m).1
  refine ⟨p, fun z => Set.indicator_apply_le' (fun m => (bounds z m).2) (by simp), fun z s l => ?_⟩
  by_cases m : z ∈ O
  · exact (semi z m s (by simpa [m] using l)).mono (by simp +contextual)
  · exact .of_forall fun y => lt_of_lt_of_le (by simpa [m] using l) (p y)

theorem continuation {r : ℝ} {o : Fin n} (bounds : ∀ z ∈ O, τ z ∈ Set.Icc 0 1)
    (semi : ∀ z ∈ O, ∀ s < τ z, ∀ᶠ y in near z, y ∈ O ∧ s < τ y)
    (rank : ∀ᶠ a in atTop, IsRank K a O τ ∧ IsRank K a O fun z => 1 - (1 - τ z) ^ 2) (pos : 0 ≤ r)
    (upper : ∀ h, ∀ z ∈ O, IsRational h z → τ z ≤ r)
    (lower : ∀ s < r, ∃ α : Fin n → ℚ_[ℓ], α ≠ 0 ∧ ∃ u : ℕ → Roots Cl, (∀ k i, ‖u k (α i) - 1‖ < (ℓ : ℝ)⁻¹ ^ 2) ∧
      ∀ β : Matrix (Fin n) (Fin n) ℚ_[ℓ], (β.updateCol o α).det ≠ 0 → ∀ᶠ k in atTop, ∀ z : Shtuka Cl n,
        (∀ i j, z.entry i j = (if j = o then α i • u k else 0) + β i j • Roots.unity) → z ∈ O ∧ s ≤ τ z) :
    ∀ z ∈ O, τ z ≤ r ∧ ∀ s < r, ∃ᶠ y in near z, y ∈ O ∧ s < τ y := by
  intro z m
  obtain ⟨a, ⟨h₁, h₂⟩, c⟩ := (rank.and (eventually_core z)).exists
  obtain ⟨w, hw, lies⟩ := exists_under c
  have S := semi_indicator bounds semi
  have e : (O.indicator fun z => 1 - (1 - τ z) ^ 2) = fun z => 1 - (1 - O.indicator τ z) ^ 2 := by ext z; by_cases m : z ∈ O <;> simp [m]
  have up (h y) (k : IsRational h y) : O.indicator τ y ≤ r := Set.indicator_apply_le' (upper h y · k) fun _ => pos
  have lo (s) (l : s < r) : ∃ z ∈ core n a, (∃ h, IsRational h z) ∧ s ≤ mean a (O.indicator τ) z := by
    obtain ⟨t, l, k⟩ := exists_between l
    obtain ⟨α, z, u, c, h⟩ := lower t k
    exact exists_le_mean S a l z c fun β d => (h β d).mono fun k h z e => by simpa [(h z e).1] using (h z e).2
  have r1 : r ≤ 1 := le_of_forall_lt_imp_le_of_dense fun s l =>
    let ⟨y, _, _, l⟩ := lo s l; l.trans ((integral_mono (S.integrable a y) (integrable_const 1) fun _ => S.le _).trans (by simp))
  have key {γ : ℝ} (p : 0 < γ) := frequently_near S hw lies p r1 (fun _ => h₁.mean_le_rational S one_ne_zero (up 1)) fun B h =>
    (le_div_iff₀' (by linarith)).1 <| le_of_forall_lt_imp_le_of_dense fun s l => by
      obtain ⟨y, c, ⟨_, k⟩, l⟩ := lo s l
      refine l.trans ((le_div_iff₀' (by linarith)).2 (le_trans ?_ (h₂.mean_le_near (e ▸ S.square) hw (by rwa [e]) c)))
      rw [e, mean, ← integral_const_mul]
      exact integral_mono ((S.integrable a y).const_mul _) (S.square.integrable a y) fun b => by
        nlinarith [S.nonneg (shift a y b), up _ (shift a y b) (by rwa [IsRational, log_shift])]
  refine ⟨not_lt.1 fun l => ?_, fun s l => ?_⟩
  · obtain ⟨t, l, k⟩ := exists_between l
    obtain ⟨y, h, m, k⟩ := ((key (sub_pos.2 l)).and_eventually (semi z m t k)).exists
    rw [Set.indicator_of_mem m] at h; linarith [lt_of_abs_lt h]
  obtain p | p := lt_or_ge s 0
  · exact fun h => pure_le_near z h ⟨m, p.trans_le (bounds z m).1⟩
  refine (key (sub_pos.2 l)).mono fun y h => ?_
  have h : s < O.indicator τ y := by linarith [neg_lt_of_abs_lt h]
  have m := Set.mem_of_indicator_ne_zero (p.trans_lt h).ne'
  exact ⟨m, by simpa [m] using h⟩

end SteinbergForms.Local.Kummer
