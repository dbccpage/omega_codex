import Gln.GaussianModel.RankTwo.Planes.Words.FibreTests
import Gln.GaussianModel.RankTwo.Planes.Words.Amplification
import Gln.GaussianModel.RankTwo.Planes.Words.ReaderValue

noncomputable section
namespace RankTwoForms.Planes.Letters
open GaussianFoundations Maass WordFlags Lin.Sub Finset
open scoped BigOperators
variable {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} {α : Type} {s : Source L α}

variable (L α) in
structure WordConstruction.Trial (R : Type) where
  {I : Type}
  {𝒰 : Ultrafilter I}
  {v : I → Tests L}
  limit : ValuedLimit 𝒰 (fun _ => L) v
  data : I → α
  reference : R

theorem WordConstruction.exists_tells (F : WordConstruction W s) (H : Type) [Fintype H] [Nonempty H] {a b : ℝ} (p : 0 ≤ a) (l : a < b) :
    ∃ (G : WordConstruction W (s.families H)) (lo hi : ℝ), lo < hi ∧ ∀ E : H → _, ∃ O,
      ∀ {I : Type} {𝒰 : Ultrafilter I} {v} (ℒ : ValuedLimit 𝒰 (fun _ => L) v) (x : I → H → α),
        ((∀ σ, ∃ e, b ≤ F.share ℒ (x · σ) (E e)) → hi ≤ G.share ℒ x O) ∧ ((∃ σ, ∀ e, F.share ℒ (x · σ) (E e) ≤ a) → G.share ℒ x O ≤ lo) := by
  have m : (0 : ℝ) < Fintype.card H := by positivity
  obtain ⟨ε, e, small⟩ := exists_pos_mul_lt (div_pos one_half_pos m) (1 + Fintype.card H)
  have one : ε ≤ 1 := by nlinarith [div_le_self one_half_pos.le (Nat.one_le_cast (α := ℝ) |>.2 (Fintype.card_pos (α := H)))]
  obtain ⟨δ, d, tiny⟩ := exists_between (lt_min (pow_pos e 2) (div_pos one_half_pos m))
  rw [lt_min_iff, lt_div_iff₀' m] at tiny
  obtain ⟨g, ⟨F₁, O₁, h₁⟩, k⟩ := amplify (X := Trial L α (H → F.T → L.Sub Unit))
    (P := fun f => ∃ (G : WordConstruction W s) (O : _ → _), ∀ ξ, f ξ = G.share ξ.limit ξ.data (O ξ.reference))
    ⟨F, ⊥, by simp [share, ratio, meanWeight₂]⟩ ⟨F, ⊤, by simp [-ValuedLimit.redPoint_apply, share, ratio, meanWeight₂, (F.chains_at ..).mass, F.mass_pos.ne']⟩
    (fun ⟨G, O, h⟩ ξ => h ξ ▸ ratio_mem ..) (fun ⟨G, E, h⟩ ⟨G', E', h'⟩ => by
      choose M A O k using G.exists_product G'
      exact ⟨⟨M, fun r => A (E r) (E' r), fun ξ => by simp [h, h', (k _ _ ξ.limit).1]⟩, M, fun r => O (E r) (E' r), fun ξ => by simp [h, h', (k _ _ ξ.limit).1]⟩)
    (f := fun e ξ => F.share ξ.limit ξ.data (ξ.reference e)) (fun e => ⟨F, (· e), fun _ => rfl⟩) p l d
  choose F₂ O₂ h₂ using F₁.exists_blocks (Fintype.card H)
  choose G O h using F₂.exists_symmetric H
  simp only [h₁] at k
  refine ⟨G, _, _, sub_lt_sub_left small 1, fun E => ⟨O (O₂ (O₁ E)), fun ℒ x => ⟨fun pass => ?_, fun ⟨σ, fail⟩ => ?_⟩⟩⟩
  · refine sub_le_comm.1 ((h _ ℒ x).2 ε ⟨e, one⟩ ?_)
    rw [← (Fintype.equivFin H).symm.surjective.range_comp]
    exact (h₂ _ ℒ).2 _ _ fun j => (sub_lt_sub_left tiny.1 1).trans_le ((k ⟨ℒ, _, E⟩).1 (pass _))
  · have a := (h₂ (O₁ E) ℒ).1 (x · σ) |>.trans (mul_le_mul_of_nonneg_left ((k ⟨ℒ, _, E⟩).2 fail) m.le)
    rw [le_sub_comm, div_le_iff₀' m]; linarith [(h (O₂ (O₁ E)) ℒ x).1 σ]

instance : SymmetricWordsExist := by
  refine ⟨fun {τ L} _ W T _ _ S J s j d => ?_⟩
  obtain ⟨ρ, r⟩ := exists_rk_special_eq_fibreCorrelation W T ⟨s, j⟩ d
  refine ⟨ρ, fun H ι _ _ _ _ A c p => ?_⟩
  obtain ⟨F, j, f⟩ := WordConstruction.exists_list W T ι ⟨s, j⟩ d A
  have := F.mass_pos
  obtain ⟨κ, q, e⟩ : ∃ κ > 0, κ = Fintype.card ι * Fintype.card T / Fintype.card F.T / F.mass := ⟨_, by positivity, rfl⟩
  choose G lo hi l O h using F.exists_tells H (a := κ * (4 * c)) (b := κ * (5 * c)) (by positivity) (by nlinarith)
  choose y X k using G.exists_value
  refine ⟨{ y with close := fun π m c => y.close m ⟨π, c⟩, tells := fun E o => ?_ }⟩
  let E' (e) := Function.extend j (fun u => E e u.1 u.2) ⊥
  refine ⟨X (O E'), lo * G.mass / 2, hi * G.mass / 2, by nlinarith [G.mass_pos], fun {I 𝒰 v} ℒ x n => ?_⟩
  intro share total
  have a (σ z) : F.share ℒ (x · σ) (E' z) = κ * share σ z := by
    simp only [share, meet, r ℒ n _ _ _ (o ..), WordConstruction.share, WordConstruction.ratio, meanWeight₂, Fintype.expect_eq_sum_div_card, ← sum_div]
    rw [← Fintype.sum_of_injective j j.injective (fun u => corr ℒ (fun i => (x i σ u.1).flag u.2) (E z u.1 u.2)) _
      (fun t m => by simp [E', Function.extend_apply' _ _ _ m]) fun u => by simp [E', j.injective.extend_apply, corr, WordConstruction.steps, f, special, ValuedLimit.lim],
      Fintype.sum_prod_type, e]
    field_simp
  have b : G.share ℒ x (O E') = 2 * total / G.mass := by rw [k _ ℒ n]; rfl
  have := h E' ℒ x
  simpa only [a, b, mul_le_mul_iff_right₀ q, le_div_iff₀ G.mass_pos, div_le_iff₀ G.mass_pos, le_div_iff₀' (zero_lt_two' ℝ),
    div_le_iff₀' (zero_lt_two' ℝ)] using this

end RankTwoForms.Planes.Letters
