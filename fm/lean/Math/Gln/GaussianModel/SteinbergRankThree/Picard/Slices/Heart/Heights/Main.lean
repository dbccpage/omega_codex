import Gln.GaussianModel.SteinbergRankThree.Picard.Slices.Heart.Heights.Twists
import Gln.GaussianModel.SteinbergRankThree.Picard.Slices.Heart.Heights.DegreeTruncation

noncomputable section

namespace SteinbergRankThree.Picard.Slices.Heights
open GaussianFoundations

variable {ι S : Type} [Fintype ι] [DecidableEq ι] [CommRing S] (R : Pencils ι S)

section
variable {R} {m D d : ι → ℕ} {E : Graded R.sec (m + D)} [Complete E.L] (h : Heights R E) {δ : ℝ}

def slope (θ : ℝ) : ℝ := 1 + (θ + 1 / 2) / 40

def Good (F : (ι → ℕ) → E.L.Sub Unit) : Prop := F ≤ E.drop.top ∧ ∃ G, h.Twists G 0.17 ∧ ∀ a ≤ D, F a = G (m + a)

omit [Fintype ι] [Complete E.L] in
theorem exists_good {G} (g : h.Twists G 0.17) : ∃ F, h.Good F ∧ ∀ a ≤ D, F a = G (m + a) :=
  have e a (l : a ≤ D) : G (m + a) ⊓ E.top (m + a) = G (m + a) := inf_eq_left.2 (g.narrow (by gcongr)).le
  ⟨_, ⟨fun _ => inf_le_right, G, g, e⟩, e⟩

def heart (l : d ≤ D) (pos : 0 < δ) (slow : ∀ a ≤ d, ∀ b ≤ d, ∀ ρ, IsNonnegMultiaffineOn (m + D) ρ → ρ (m + a) ≤ (1 + min δ 1 / 100) * ρ (m + b)) : Heart R E.drop d δ :=
  have le {a} (p : a ≤ d) : m + a ≤ m + D := by grw [p, l]
  { bot_eq _ := h.bot_eq _
    regular := h.regular.drop
    Low a θ A B := a ≤ d ∧ Gentle (h.ht (m + a)) (E.top (m + a)) (slope θ) A B
    low_le g := ⟨g.1, g.2.left, g.2.right⟩
    low_mono g p b w e := ⟨g.1, g.2.mono (by unfold slope; gcongr) b w e⟩
    low_trans _ _ l g k := ⟨g.1, g.2.trans k.2 l⟩
    low_isLUB p w l k := ⟨p, (h.submodular (le p)).gentle_isLUB w l fun X m => (k X m).2⟩
    low_image e p s g := ⟨p, h.gentle_image (by rw [add_assoc, e]) (le p) s g.2⟩
    Good := h.Good
    good_bot := ⟨bot_le, h.twists_bot.imp fun _ f => ⟨f.1, fun _ _ => (f.2 _ (by gcongr)).symm⟩⟩
    le_top g := g.1
    generated := fun ⟨_, G, g, e⟩ p => by
      simp only [e _ p, e _ (le_self_add.trans p), ← add_assoc]; exact (g.gen (by grw [add_assoc, p])).symm
    saturated := @fun _ a k _ ⟨_, G, g, e⟩ p t i => by
      simp only [e _ p, e _ (le_self_add.trans p), ← add_assoc] at i ⊢; exact (g.mem_iff (k := k) (by grw [add_assoc, p])).2 ⟨t, i⟩
    exists_good := fun ⟨p, g⟩ high => by
      obtain ⟨Y, y, k, s⟩ := (h.submodular (le p)).exists_cut g.left le_rfl (slope (-3))
      obtain rfl := (high Y ⟨p, k⟩).antisymm y.1
      obtain ⟨G, o, rfl⟩ := h.exists_twists (le p) (g.narrow (r := 0.07) s (by norm_num [slope]) (by norm_num [slope])) 0.17
      exact (h.exists_good o).imp fun _ f => ⟨f.1, f.2 _ (p.trans l)⟩
    low_twist := by
      rintro _ _ a b θ ⟨-, F, f, e⟩ ⟨-, G, g, e'⟩ i q ⟨x, y⟩ ⟨p, low⟩
      simp only [e, e', p.trans l, q.trans l] at i low ⊢
      have u := lt_min pos one_pos
      have v := min_le_right δ 1
      refine ⟨q, (f.gentle (c' := slope (θ + min δ 1)) g (le p) (le q) i low (slow a p b q) (slow b q a p) (by positivity) ?_ ?_ ?_ ?_).mono ?_ le_rfl
        (f.narrow (le q)).le rfl⟩ <;> unfold slope <;> nlinarith [min_le_left δ 1, mul_le_mul_of_nonneg_left y (mul_pos u u).le] }

end

theorem exists_heart (d : ι → ℕ) {δ : ℝ} (p : 0 < δ) : ∃ D₀, ∀ m ≥ D₀, ∀ D ≥ D₀, ∃ C ≥ 0, ∀ (E : Graded R.sec (m + D)) [Complete E.L] (h : Heights R E),
    ∃ H : Heart R E.drop d δ, ∀ (A : E.Sub), ∀ ε ≥ 0, (∀ a ≤ m + D, Narrow (h.ht a) (E.top a) (A.obj a) (1 / 200) ε) →
      (∀ a b k, a + Pi.single k 1 = b → b ≤ m + D → exc (A.obj b) (R.gen E a b k (A.obj a)) ≤ ε) →
        ∃ F, H.Near A.drop F (C * ε) ∧ ∀ a ≤ D, dist (F a) (A.obj (m + a)) ≤ C * ε := by
  obtain ⟨D₀, slow⟩ := IsNonnegMultiaffineOn.exists_margin d (t := 1 + min δ 1 / 100) (by simpa)
  refine ⟨D₀ ⊔ d, fun m u D v => ⟨2 ^ (∑ k, (m + D) k) * (10 ^ 5 + 1) + 200, by positivity, fun E _ h => ?_⟩⟩
  obtain ⟨v, l⟩ := sup_le_iff.1 v
  refine ⟨h.heart l p (slow m (le_sup_left.trans u) D v), fun A ε ε0 n gen => ?_⟩
  have le {a} (p : a ≤ D) : m + a ≤ m + D := by gcongr
  obtain ⟨X, x, near⟩ := (h.submodular zero_le).exists_narrow (h.mono 0) (n 0 zero_le)
  obtain ⟨G, g, rfl⟩ := h.exists_twists zero_le x 0.17
  obtain ⟨F, good, e⟩ := h.exists_good g
  have key a (q : a ≤ D) : dist (F a) (A.obj (m + a)) + ε ≤ 2 ^ (∑ k, (m + D) k) * (10 ^ 5 * ε + ε) := by
    grw [e a q, g.dist_le A gen (le q), near]; gcongr with k; exacts [one_le_two, le q k]
  refine ⟨F, ⟨good, ?_, ?_⟩, fun a q => by linarith [key a q]⟩
  · obtain ⟨X, x, k, q⟩ := (h.submodular (le zero_le)).exists_gentle (n _ (le zero_le))
    refine ⟨X, x, ⟨zero_le, k.mono (by norm_num [slope]) le_rfl bot_le rfl⟩, ?_⟩
    grw [excess_le_dist₂, dist_triangle_right _ _ (A.obj (m + 0))]; linarith [key 0 zero_le]
  · obtain ⟨X, x, k, q⟩ := (h.submodular (le l)).exists_steep (n _ (le l))
    refine ⟨X, x.1, ⟨x.2, fun _ g => g.2.le_of_steep k (by norm_num [slope])⟩, ?_⟩
    grw [excess_le_dist₂, dist_triangle_right _ _ (A.obj (m + d))]; linarith [key d l]

end SteinbergRankThree.Picard.Slices.Heights
