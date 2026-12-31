import Gln.GaussianModel.SteinbergRankThree.Separation.SpecialFibre.Charts.Norms
import Gln.GaussianModel.RankTwo.Foundations.TensorProducts.Multiplication

namespace SteinbergRankThree.Separation
open GaussianFoundations Lin.Sub Maass RankTwoForms RankTwoForms.ValuedField Finset

variable {L : Lin} [Tensor L] [ValuedField L] {σ : Type} {T : Set Site} {I J Λ Λ' M M₀ M₁ : L.Mod Unit} {A B Z₀ Z₁ : L.Sub Unit} {a θ : ℝ}

theorem IsNorm.spans_of_le (h : IsNorm Λ) (l : Λ ≤ M) : span M = ⊤ := top_unique (h.spans ▸ span.mono l)

theorem IsNorm.mul (h : IsNorm I) (h' : IsNorm J) (s : Apart I J := by sites) : IsNorm (I * J) :=
  ⟨by simp [h.spans, h'.spans], by simpa using h.bounded.mul h'.bounded⟩

theorem sub_sup_inf_mul_le (s : span I = ⊤) (_ : Lies Tᶜ I) (_ : On Tᶜ B) (_ : Lies T J) (_ : On T A) :
    sub (B ⊔ A) ⊓ I * J ≤ (I ⊓ sub B) * J ⊔ sub A := by
  have e : I * (J ⊔ sub A) = I * J ⊔ sub A := by rw [mul_sup_eq]; simp [s]
  calc _ ≤ (sub A ⊔ sub B) ⊓ I * (J ⊔ sub A) := inf_le_inf (by simp) (by simp [e])
    _ = sub A ⊔ (I ⊓ sub B) * (J ⊔ sub A) := by rw [sup_inf_assoc_of_le _ (by simp [e]), inf_sub_mul, inf_comm]
    _ ≤ _ := by rw [mul_sup_eq, mul_sub_eq]; exact sup_le le_sup_right (sup_le_sup_left (sub.mono inf_le_right) _)

variable (n : IsNorm Λ') (l : Λ ≤ M) (o : Lies Tᶜ Λ' ∧ Lies Tᶜ M₀ ∧ Lies Tᶜ M₁ ∧ On Tᶜ Z₀ ∧ On Tᶜ Z₁ ∧ Lies T Λ ∧ Lies T M ∧ On T A) (z : Z₁ ≤ Z₀)

include l o z in
theorem low_step (s : span M₁ = ⊤) (s' : span Λ' = ⊤) (p : 0 ≤ a) (h₀ : sub Z₀ ⊓ M₀ ≤ Λ') (h₁ : sub Z₁ ⊓ M₁ ≤ Λ') (h : sub A ⊓ twist a M ≤ Λ) :
    sub (Z₁ ⊔ Z₀ ⊓ A) ⊓ (M₁ * twist a Λ ⊓ M₀ * twist a M) ≤ Λ' * Λ := by
  obtain ⟨_, _, _, _, _, _, _, _⟩ := o
  rw [inf_comm] at h₀ h₁
  have x : sub (Z₁ ⊔ A) ⊓ M₁ * twist a Λ ≤ Λ' * (twist a Λ ⊔ sub A) := by
    rw [mul_sup_eq, mul_sub_eq, s', top_inf_eq]
    exact (sub_sup_inf_mul_le (T := T) s ‹_› ‹_› (by sites) ‹_›).trans (sup_le_sup_right (mul_le_mul_of_apart h₁ le_rfl) _)
  have y : sub Z₀ ⊓ M₀ * twist a M ≤ Λ' * twist a M := by rw [inf_comm, ← inf_sub_mul]; exact mul_le_mul_of_apart h₀ le_rfl
  have w : (twist a Λ ⊔ sub A) ⊓ twist a M ≤ Λ := by rw [sup_inf_assoc_of_le _ (by simpa)]; exact sup_le (twist_le _ p) h
  refine le_trans ?_ (mul_le_mul_of_apart (I := Λ') le_rfl w)
  rw [mul_inf_eq]
  exact le_inf (le_trans (inf_le_inf (sub.mono (sup_le_sup_left inf_le_right _)) inf_le_left) x)
    (le_trans (inf_le_inf (sub.mono (sup_le z inf_le_left)) inf_le_right) y)

include n l o z in
theorem up_step (h₀ : sub Z₁ ⊓ Λ' ≤ twist θ M₀) (h₁ : sub Z₀ ⊓ Λ' ≤ M₁) (h₂ : sub Z₀ ⊓ Λ' ≤ M₀) (h : sub A ⊓ Λ ≤ twist θ M) :
    sub (Z₁ ⊔ Z₀ ⊓ A) ⊓ Λ' * Λ ≤ M₁ * Λ ⊓ twist θ (M₀ * M) := by
  obtain ⟨_, _, _, _, _, _, _, _⟩ := o
  rw [inf_comm] at h₀ h₁ h₂ h
  have x : sub (Z₁ ⊔ Z₀ ⊓ A) ⊓ Λ' * Λ ≤ (Λ' ⊓ sub Z₀) * Λ := by
    rw [inf_sub_mul, inf_comm]; exact inf_le_inf_left _ (sub.mono (sup_le z inf_le_left))
  have y : sub (Z₁ ⊔ Z₀ ⊓ A) ⊓ Λ' * Λ ≤ (Λ' ⊓ sub Z₁) * Λ ⊔ sub A :=
    (inf_le_inf_right _ (sub.mono (sup_le_sup_left inf_le_right _))).trans (sub_sup_inf_mul_le (T := T) n.spans ‹_› ‹_› ‹_› ‹_›)
  have w : (Λ' ⊓ sub Z₁) * Λ ≤ (Λ' ⊓ sub Z₀) * Λ := mul_le_mul_of_apart (inf_le_inf_left _ (sub.mono z)) le_rfl
  refine le_inf (x.trans (mul_le_mul_of_apart h₁ le_rfl)) ((le_inf y x).trans ?_)
  rw [sup_inf_assoc_of_le _ w, inf_comm (sub A), ← mul_inf_sub]
  exact sup_le (twist_mul θ M₀ M ▸ mul_le_mul_of_apart h₀ l) (mul_twist θ M₀ M ▸ mul_le_mul_of_apart h₂ h)

theorem exists_thresholds (F : Finset σ) {S : σ → Set Site} (d : Pairwise fun p q => Disjoint (S p) (S q)) {Λ : σ → L.Mod Unit}
    (h : ∀ p, IsNorm (Λ p) ∧ Lies (S p) (Λ p)) : ∃ Λ' : L.Mod Unit, IsNorm Λ' ∧ Lies (⋃ p ∈ F, S p) Λ' ∧
      ∀ M : σ → L.Mod Unit, (∀ p, Λ p ≤ M p ∧ Lies (S p) (M p)) → ∀ k, ∃ M' ≥ Λ', Lies (⋃ p ∈ F, S p) M' ∧
        ∀ Z : σ → L.Sub Unit, (∀ p, On (S p) (Z p)) →
          (∀ a : σ → ℝ, (∀ p, 0 ≤ a p ∧ sub (Z p) ⊓ twist (a p) (M p) ≤ Λ p) → sub (atLeast F Z k) ⊓ twist (∑ p ∈ F, a p) M' ≤ Λ') ∧
          ∀ θ ≥ 0, (∀ p, sub (Z p) ⊓ Λ p ≤ twist θ (M p)) → ∀ (j : ℕ) (r : ℤ), #F + r ≤ j + k → sub (atLeast F Z j) ⊓ Λ' ≤ twist (r * θ) M' := by
  classical
  induction F using Finset.induction with
  | empty =>
    refine ⟨_, isNorm_ball, by simp, fun M _ k => ?_⟩
    obtain _ | k := k
    · refine ⟨_, le_rfl, by simp, fun Z _ => ⟨by simp, fun θ t _ j r l => ?_⟩⟩
      obtain _ | j := j
      · exact inf_le_right.trans (le_twist _ (mul_nonpos_of_nonpos_of_nonneg (by simpa using l) t))
      · simp
    · exact ⟨⊤, le_top, by simp⟩
  | insert p F np ih =>
    obtain ⟨Λ', n, o, ih⟩ := ih
    have s : (⋃ q ∈ F, S q) ⊆ (S p)ᶜ := Set.iUnion₂_subset fun q m => (d (ne_of_mem_of_not_mem m np)).subset_compl_right
    rw [set_biUnion_insert]
    generalize e : (⋃ q ∈ F, S q) = U at o ih s
    have op := (h p).2
    refine ⟨Λ' * Λ p, n.mul (h p).1, by sites, fun M m k => ?_⟩
    obtain ⟨M₁, l₁, o₁, h₁⟩ := ih M m k
    obtain ⟨M₀, l₀, o₀, h₀⟩ := ih M m (k - 1)
    obtain ⟨l, om⟩ := m p
    clear ih
    refine ⟨M₁ * Λ p ⊓ M₀ * M p, le_inf (mul_le_mul_of_apart l₁ le_rfl) (mul_le_mul_of_apart l₀ l), by sites, fun Z z => ?_⟩
    have oz (j) : On (S p)ᶜ (atLeast F Z j) := (On _).atLeast fun q m => On.compl (z q) (d (ne_of_mem_of_not_mem m np).symm)
    have step (j) : atLeast (insert p F) Z j = atLeast F Z j ⊔ atLeast F Z (j - 1) ⊓ Z p := by
      obtain _ | j := j
      · simp
      · exact atLeast_insert_indep np fun q m => On.indep (z q) (z p) (d (ne_of_mem_of_not_mem m np))
    have all (x y j) := And.intro (Lies.mono o s) <| And.intro (Lies.twist (Lies.mono o₀ s) x) <| And.intro (Lies.twist (Lies.mono o₁ s) y) <|
      And.intro (oz (j - 1)) <| And.intro (oz j) <| And.intro op <| And.intro om (z p)
    refine ⟨fun a x => ?_, fun θ t x j r c => ?_⟩
    · simpa [step, sum_insert np, twist_twist] using low_step l (all _ _ k) (atLeast_antitone _ _ (Nat.sub_le ..)) (by simpa using n.spans_of_le l₁) n.spans
        (x p).1 ((h₀ Z z).1 a x) ((h₁ Z z).1 a x) (x p).2
    · rw [card_insert_of_notMem np] at c
      have w : θ + (r - 1 : ℤ) * θ = r * θ := by push_cast; ring
      have := up_step n l (all _ _ j) (atLeast_antitone _ _ (Nat.sub_le ..)) (by rw [twist_twist, w]; exact (h₀ Z z).2 θ t x j r (by omega))
        ((h₁ Z z).2 θ t x (j - 1) r (by omega)) ((h₀ Z z).2 θ t x (j - 1) (r - 1) (by omega)) (x p)
      rwa [twist_mul, twist_mul, twist_twist, w, ← Hom.map_inf (twist _), ← step] at this

theorem exists_threshold (F : Finset σ) {S : σ → Set Site} (d : Pairwise fun p q => Disjoint (S p) (S q)) {Λ : σ → L.Mod Unit}
    (h : ∀ p, IsNorm (Λ p) ∧ Lies (S p) (Λ p)) : ∃ Λ' : L.Mod Unit, IsNorm Λ' ∧ Lies (⋃ p ∈ F, S p) Λ' ∧
      ∀ M : σ → L.Mod Unit, (∀ p, Λ p ≤ M p ∧ Lies (S p) (M p)) → ∀ k, ∃ M' ≥ Λ', Lies (⋃ p ∈ F, S p) M' ∧
        ∀ Z : σ → L.Sub Unit, (∀ p, On (S p) (Z p)) →
          (∀ a : σ → ℝ, (∀ p, 0 ≤ a p ∧ sub (Z p) ⊓ twist (a p) (M p) ≤ Λ p) → sub (atLeast F Z k) ⊓ twist (∑ p ∈ F, a p) M' ≤ Λ') ∧
          ∀ θ ≥ 0, (∀ p, sub (Z p) ⊓ Λ p ≤ twist θ (M p)) → ∀ j r : ℕ, #F + r ≤ j + k → sub (atLeast F Z j) ⊓ Λ' ≤ twist (r * θ) M' := by
  obtain ⟨Λ', n, o, h⟩ := exists_thresholds F d h
  refine ⟨Λ', n, o, fun M m k => ?_⟩
  obtain ⟨M', l, o, h⟩ := h M m k
  exact ⟨M', l, o, fun Z z => ⟨(h Z z).1, fun θ t x j r c => (h Z z).2 θ t x j r (by omega)⟩⟩

end SteinbergRankThree.Separation
