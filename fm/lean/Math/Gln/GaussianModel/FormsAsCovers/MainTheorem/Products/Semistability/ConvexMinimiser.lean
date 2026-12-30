import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.Semistability.LowSlopeSubspaces

noncomputable section

namespace FormsAsCovers.Summit.Products

open Row Finset

section

variable {L L' : Type*} [Row L] [Row L'] {w : Weight} {A X : L} {S : L → L'} {k : ℕ} {ζ μ t e : ℝ}

def Covers (S : L → L') (k : ℕ) (ζ : ℝ) : Prop := ∀ ⦃A X⦄, A ≤ X → ∃ Y, A ≤ Y ∧ Y ≤ X ∧ len X - len Y ≤ ζ ∧
  ∀ ⦃w e⦄, Low w A X e → ∃ C, S Y ≤ C ∧ C ≤ S X ∧ Low w (S A) C (k * e)

@[simps] def Weight.up (w : Weight) : Weight := { w with l := 0 }

theorem Weight.up_mono (w : Weight) : Monotone (w.up.val (L := L)) := fun _ _ h => by simpa using w.up.le_sub h

theorem Covers.low (c : Covers S k ζ) (mono : Monotone S) (l : A ≤ X) (slope : 0 ≤ w.l) (μp : 0 < μ)
    (best : ∀ ⦃Y⦄, A ≤ Y → Y ≤ X → w.val X + μ * w.up.val (S X) ≤ w.val Y + μ * w.up.val (S Y) + t) (small : t + w.l * ζ ≤ μ * e) :
    Low w (S A) (S X) (k * t + e) := fun N n => by
  have low : Low w A X t := Least.low (B := X) ⟨l, le_rfl, fun Y a b => by nlinarith [best a b, w.up_mono (mono b)]⟩
  obtain ⟨Y, a, b, near, cover⟩ := c l
  obtain ⟨C, c, d, lc⟩ := cover low
  have gap : w.up.val (S X) - w.up.val (S Y) ≤ e := le_of_mul_le_mul_left (by
    linarith [best a b, abs_of_nonneg slope ▸ w.le_sub b, mul_le_mul_of_nonneg_left near slope]) μp
  have m := w.up.mod (S X) (C ⊔ N)
  rw [← sup_assoc, sup_of_le_left d] at m
  linarith [lc n, Weight.sub_le (w := w.up) (w' := w) le_rfl le_rfl slope (sup_le_sup_right d N), w.up_mono (le_inf (mono b) (c.trans (le_sup_left (b := N))))]

end

structure Profiles where
  Ψ : Type
  IsMean (ψ : Ψ) {n : ℕ} (p : Fin n → ℝ) (χ : Fin n → Ψ) : Prop
  nonneg {ψ n p χ} : @IsMean ψ n p χ → ∀ i, 0 ≤ p i
  sum {ψ n p χ} : @IsMean ψ n p χ → ∑ i, p i = 1

namespace Profiles

variable (𝓢 : Profiles) {f g : 𝓢.Ψ → ℝ} {c t : ℝ}

def Concave (f : 𝓢.Ψ → ℝ) : Prop := ∀ ⦃ψ n p χ⦄, 𝓢.IsMean (n := n) ψ p χ → ∑ i, p i * f (χ i) ≤ f ψ

def Most (ψ : 𝓢.Ψ) (β : ℝ) (q : 𝓢.Ψ → Prop) : Prop := ∀ ⦃n p χ⦄, 𝓢.IsMean (n := n) ψ p χ → ∃ s, ∑ i ∈ s, p i ≤ β ∧ ∀ i ∉ s, q (χ i)

variable {𝓢} {ψ : 𝓢.Ψ} {β β' : ℝ} {q q' : 𝓢.Ψ → Prop}

theorem Concave.const (c : ℝ) : 𝓢.Concave fun _ => c := fun _ _ _ _ h => by simp [← sum_mul, 𝓢.sum h]

theorem Concave.add (h : 𝓢.Concave f) (k : 𝓢.Concave g) : 𝓢.Concave fun ψ => f ψ + g ψ := fun _ _ _ _ m => by
  simpa [mul_add, sum_add_distrib] using add_le_add (h m) (k m)

theorem Concave.mul (h : 𝓢.Concave f) (p : 0 ≤ c) : 𝓢.Concave fun ψ => c * f ψ := fun _ _ _ _ m => by
  simpa [mul_sum, mul_left_comm] using mul_le_mul_of_nonneg_left (h m) p

theorem Concave.sum {κ : Type*} (s : Finset κ) {f : κ → 𝓢.Ψ → ℝ} (h : ∀ k ∈ s, 𝓢.Concave (f k)) : 𝓢.Concave fun ψ => ∑ k ∈ s, f k ψ := fun _ _ _ _ m => by
  simp only [mul_sum]; exact sum_comm.trans_le (sum_le_sum fun k a => h k a m)

theorem Concave.most (h : 𝓢.Concave f) (low : ∀ χ, c ≤ f χ) (p : 0 < t) (near : f ψ ≤ c + β * t) : 𝓢.Most ψ β fun χ => f χ ≤ c + t := fun n a χ m => by
  refine ⟨univ.filter fun i => c + t < f (χ i), le_of_mul_le_mul_right ?_ p, by simp⟩
  have k := (h.add (.const (-c))) m
  rw [sum_mul, sum_filter]
  refine ((sum_le_sum fun i _ => ?_).trans k).trans (by linarith)
  split <;> nlinarith [𝓢.nonneg m i, low (χ i)]

theorem Most.mono (h : 𝓢.Most ψ β q) (k : ∀ χ, q χ → q' χ) : 𝓢.Most ψ β q' := fun _ _ _ m => (h m).imp fun _ s => ⟨s.1, fun i n => k _ (s.2 i n)⟩

variable (𝓢) in
def Slice (β : ℝ) (q : 𝓢.Ψ → Prop) : Prop := ∃ e, 𝓢.Concave e ∧ (∀ ψ, 0 ≤ e ψ) ∧ (∃ ψ, e ψ ≤ β) ∧ ∀ ψ, e ψ ≤ 1 → q ψ

theorem Slice.mono (h : 𝓢.Slice β q) (k : ∀ χ, q χ → q' χ) : 𝓢.Slice β q' := let ⟨e, a, b, c, d⟩ := h; ⟨e, a, b, c, fun ψ l => k ψ (d ψ l)⟩

theorem Slice.true (ψ : 𝓢.Ψ) (p : 0 ≤ β) : 𝓢.Slice β fun _ => True := ⟨_, .const 0, by simp, ⟨ψ, p⟩, by simp⟩

theorem Slice.most (h : 𝓢.Slice β q) (l : β ≤ 1) : ∃ ψ, q ψ ∧ 𝓢.Most ψ β q :=
  let ⟨_, a, b, ⟨ψ, c⟩, d⟩ := h; ⟨ψ, d ψ (c.trans l), (a.most b one_pos (by simpa)).mono (by simpa)⟩

theorem Slice.best {C : Type*} [Nonempty C] {v : C → 𝓢.Ψ → ℝ} {B : ℝ} (s : 𝓢.Slice (1 / 2) q) (h : ∀ x, 𝓢.Concave (v x)) (bound : ∀ x ψ, |v x ψ| ≤ B)
    (p : 0 < t) (βp : 0 < β) : ∃ x, 𝓢.Slice β fun χ => q χ ∧ ∀ y, v x χ ≤ v y χ + t := by
  obtain ⟨e, k, nonneg, ⟨ψ, start⟩, good⟩ := s
  have : Nonempty 𝓢.Ψ := ⟨ψ⟩
  obtain ⟨x₀⟩ := ‹Nonempty C›
  have Λp : 0 < 4 * B + 2 * t := by linarith [(abs_nonneg _).trans (bound x₀ ψ)]
  let f (z : C × 𝓢.Ψ) := v z.1 z.2 + (4 * B + 2 * t) * e z.2
  have low x χ : ⨅ z, f z ≤ v x χ + (4 * B + 2 * t) * e χ := ciInf_le (f := f) ⟨-B, Set.forall_mem_range.2 fun z =>
    le_add_of_le_of_nonneg (abs_le.1 (bound ..)).1 (mul_nonneg Λp.le (nonneg _))⟩ (x, χ)
  obtain ⟨⟨x, ψ'⟩, near⟩ := exists_lt_of_ciInf_lt (lt_add_of_pos_right (⨅ z, f z) (mul_pos p βp))
  have key χ (l : v x χ + (4 * B + 2 * t) * e χ ≤ (⨅ z, f z) + t) : e χ ≤ 1 ∧ ∀ y, v x χ ≤ v y χ + t :=
    ⟨le_of_mul_le_mul_left (by nlinarith [low x₀ ψ, abs_le.1 (bound x₀ ψ), abs_le.1 (bound x χ)]) Λp, fun y => by linarith [low y χ]⟩
  refine ⟨x, _, (((h x).add (k.mul Λp.le)).add (.const (-⨅ z, f z))).mul (inv_nonneg.2 p.le),
    fun χ => mul_nonneg (by positivity) (by linarith [low x χ]), ⟨ψ', (inv_mul_le_iff₀ p).2 ?_⟩, fun χ l => (key χ ?_).imp_left (good χ)⟩
  exacts [by simp only [f] at near ⊢; linarith, by linarith [(inv_mul_le_iff₀ p).1 l]]

end Profiles

end FormsAsCovers.Summit.Products
