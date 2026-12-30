import Gln.GaussianModel.SteinbergRankThree.Surface.FatPointVanishing
import Gln.GaussianModel.MaassForms.Variety.Systems

noncomputable section
namespace SteinbergRankThree.Gauss.Cell
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Divisor Filter Topology

variable {F : Lin} [Tensor F] {R : Set Site} {N A B₀ B₁ N' A' B' C I J : F.Sub Unit} {c c' g δ δ' : ℝ}

theorem excess_inf_le_mul (n : On R N) (a : On R A) (b : On R B₁) (n' : On Rᶜ N') (a' : On Rᶜ A') :
    exc (N ⊓ N' ⊓ (B₁ ⊔ A')) (A ⊔ A') ≤ exc B₁ A * exc N' A' := by
  have h := excess_inf_sup_of_on_compl₂ n a n' a'
  have k := excess_inf_sup_of_on_compl₂ n (Class.sup _ a b) n' a'
  have l : exc N A - exc N (A ⊔ B₁) ≤ exc B₁ A := by linarith [excess_triangle₄ N (A ⊔ B₁) A, excess_sup_le₂ A B₁ A, excess_self₃ A]
  have := exc_nonneg N' A'
  grw [← l, sub_mul, ← h, ← k]
  refine (excess_mono₃ (inf_le_inf_left _ (sup_le_sup_right (le_sup_right (a := A)) _)) le_rfl).trans_eq ?_
  simp only [excess_eq_rank_sub_rank_inf₂]
  rw [inf_assoc (N ⊓ N'), inf_eq_right.2 (sup_le_sup_right le_sup_left A')]; ring

theorem excess_product_sup_le_add (n : On R N) (a : On R A) (b₀ : On R B₀) (b₁ : On R B₁) (n' : On Rᶜ N') (a' : On Rᶜ A') (b' : On Rᶜ B') (le : B₁ ≤ B₀) :
    exc (N ⊓ N' ⊓ ((B₁ ⊔ B') ⊓ (B₀ ⊔ A'))) (A ⊔ A') ≤ exc B₁ A * exc N' A' + (exc B₀ A - exc B₁ A) * exc B' A' := by
  have l : (B₁ ⊔ B') ⊓ (B₀ ⊔ A') ≤ (B₀ ⊔ (B₁ ⊔ A)) ⊓ (B' ⊔ A') ⊔ (B₁ ⊔ A ⊔ A') := by
    rw [← sup_assoc (_ ⊓ _), inf_sup_assoc_of_le _ le_sup_right, inf_comm (B₀ ⊔ (B₁ ⊔ A)), inf_sup_assoc_of_le _ (by order)]
    exact inf_le_inf (by order) (by order)
  have o := Class.sup _ b₁ a
  grw [excess_triangle₄ _ (N ⊓ N' ⊓ (B₁ ⊔ A ⊔ A')), excess_inf_le_mul n a o n' a', excess_inf_inf, l, Jets.excess_sup_self₁₀,
    excess_inf_sup_of_on_compl₂ (Class.sup _ b₀ o) o (Class.sup _ b' a') a']
  simp only [Jets.excess_sup_self₁₀, excess_self₃]
  rw [Jets.excess_sup_right_eq_sub₃ B₀, sup_eq_left.2 le]; linarith

variable [Complete F] [IsRich F] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface F G P} (v : S.Var) {E E' : Profile G}
  {W W' : ℝ → F.Sub Unit}

def Nearly (E : Profile G) (δ : ℝ) (N A I : F.Sub Unit) : Prop := ∃ B, v.Vanishes E I B ∧ exc B A ≤ δ * exc N A

def GradedAt (ρ : ℝ) (E : Profile G) (c : ℝ) (N A : F.Sub Unit) (W : ℝ → F.Sub Unit) : Prop :=
  ∀ t, ∃ B, (∀ j, v.Vanishes ((j - t) • E) (W j) B) ∧ exc B A ≤ Real.exp (c - ρ * t) * exc N A

abbrev Graded := GradedAt v 1

variable {v}

theorem exists_off {α : Type} {E : α → Profile G} {W : α → F.Sub Unit} {Z : Set Site} (h : ∀ j, v.Vanishes (E j) (W j) B₀) (r : R.Countable)
    (z : Z.Countable) (d : R ⊆ Zᶜ) (a : On R A) (w : ∀ j, On R (W j)) : ∃ B, (∀ j, v.Vanishes (E j) (W j) B) ∧ exc B A = exc B₀ A ∧ On Zᶜ B := by
  obtain ⟨g, U, f, -, -, u, n⟩ := exists_perm_fresh r z B₀
  refine ⟨perm g B₀, fun j => On.fixed (w j) f ▸ (h j).perm g, ?_, On.mono n (Set.union_subset d u.subset_compl_left)⟩
  rw [← (perm g).excess_hom_eq B₀, On.fixed a f]

namespace Nearly

theorem mono (h : Nearly v E δ N A I) (e : E' ≤ E) (d : δ ≤ δ') (l : J ≤ I) : Nearly v E' δ' N A J :=
  h.imp fun _ h => ⟨h.1.mono e l le_rfl h.1.1, h.2.trans (mul_le_mul_of_nonneg_right d (exc_nonneg ..))⟩

theorem zero : Nearly v 0 0 N A I := ⟨⊥, v.vanishes_zero (Class.bot _), by simp [excess_eq_zero₂.2]⟩

theorem copy (h : Nearly v E δ N A I) (g) : Nearly v E δ (perm g N) (perm g A) (perm g I) := let ⟨_, h, l⟩ := h; ⟨_, h.perm g, by simpa using l⟩

theorem sup : Nearly v E δ N A I → Nearly v E δ' N A J → Nearly v E (δ + δ') N A (I ⊔ J)
  | ⟨B, h, l⟩, ⟨C, k, m⟩ => have f := Class.sup _ h.1 k.1
    ⟨B ⊔ C, (h.mono le_rfl le_rfl le_sup_left f).sup (k.mono le_rfl le_rfl le_sup_right f), by grw [excess_sup_le₂, l, m, add_mul]⟩

theorem off (h : Nearly v E δ N A I) (r : R.Countable) (a : On Rᶜ A) (i : On Rᶜ I) : ∃ B, v.Vanishes E I B ∧ exc B A ≤ δ * exc N A ∧ On Rᶜ B := by
  obtain ⟨B, h, l⟩ := h
  obtain ⟨U, d, u, o⟩ := On.exists_countable_family (X := ![A, I]) (Fin.forall_fin_two.2 ⟨a, i⟩)
  obtain ⟨C, k, e, n⟩ := exists_off (A := A) (fun _ : Unit => h) u r d (o 0) fun _ => o 1
  exact ⟨C, k (), e ▸ l, n⟩

theorem mul (h : Nearly v E δ N A I) (k : Nearly v E' δ' N' A' J) (s : v.const (N ⊓ N')) (l : I ⊓ J ≤ N ⊓ N') (n : On R N) (a : On R A) (i : On R I)
    (n' : On Rᶜ N') (a' : On Rᶜ A') (j : On Rᶜ J) : Nearly v (E + E') (δ + δ') (N ⊓ N') (A ⊔ A') (I ⊓ J) := by
  obtain ⟨U, d, u, o⟩ := On.exists_countable_family (S := Rᶜ) (X := ![N', A', J]) (by simp [Fin.forall_fin_succ, *])
  replace d := Set.subset_compl_comm.1 d
  obtain ⟨B, h, e, b⟩ := h.off u (On.mono a d) (On.mono i d)
  obtain ⟨Z, d, z, p⟩ := On.exists_countable_family (S := Uᶜ) (X := ![N, A, B]) (by simp [Fin.forall_fin_succ, On.mono _ d, *])
  replace o (i) := On.mono (o i) (Set.subset_compl_comm.1 d)
  obtain ⟨C, k, f, c⟩ := k.off z (o 1) (o 2)
  refine ⟨_, ((v.vanishes_of_le s (v.const_le s) le_rfl).inf (h.mul k ⟨Z, p 2, o 2⟩)).mono le_rfl (le_inf l le_rfl) le_rfl
    (Class.inf _ (v.const_le s) (Class.sup _ h.1 k.1)), ?_⟩
  have x := excess_inf_le_mul (N := N) (A := A) (B₁ := B) (N' := N') (A' := C ⊔ A') (p 0) (p 1) (p 2) (o 0) (Class.sup _ c (o 1))
  have y := excess_inf_le_mul (N := N') (A := A') (N' := N) (A' := A) (o 0) (o 1) (Class.sup _ c (o 1)) (by simpa using p 0) (by simpa using p 1)
  have tri := excess_triangle₄ (N ⊓ N' ⊓ (B ⊔ (C ⊔ A'))) ((A ⊔ (C ⊔ A')) ⊓ (N ⊓ N')) (A ⊔ A')
  change exc (_ ⊓ (C ⊔ A' ⊔ A)) _ ≤ exc (C ⊔ A') _ * _ at y
  rw [Jets.excess_inf_of_le₈ inf_le_left] at tri
  rw [Jets.excess_sup_self₁₀, inf_comm, inf_comm N', sup_comm _ A, sup_comm A'] at y
  have := mul_le_mul e (excess_mono₃ (le_refl N') (le_sup_right (a := C) (b := A'))) (exc_nonneg ..) ((exc_nonneg ..).trans e)
  refine (excess_mono₃ (inf_le_inf_left _ (sup_le_sup_left le_sup_left _)) le_rfl).trans (tri.trans ?_)
  rw [excess_inf_sup_of_on_compl₂ n a n' a']
  linarith [mul_le_mul_of_nonneg_right f (exc_nonneg N A)]

end Nearly

namespace GradedAt
variable {ρ b : ℝ}

theorem mono (h : GradedAt v ρ E c N A W) (d : c ≤ c') (l : W' ≤ W) : GradedAt v ρ E c' N A W' := fun t =>
  (h t).imp fun _ h => ⟨fun j => (h.1 j).mono le_rfl (l j) le_rfl (h.1 j).1, h.2.trans (by gcongr; apply exc_nonneg)⟩

theorem nearly (h : GradedAt v ρ E c N A W) (j t) : Nearly v ((j - t) • E) (Real.exp (c - ρ * t)) N A (W j) := (h t).imp fun _ h => ⟨h.1 j, h.2⟩

theorem nil (z : 0 ≤ ρ) (h : ∀ j > 0, W j = ⊥) : GradedAt v ρ E 0 ⊤ ⊥ W := fun t => by
  obtain l | l := le_total t 0
  · exact ⟨⊤, fun j => (v.vanishes_of_le (Class.top _) (Class.top _) le_rfl).mono le_rfl le_top le_rfl (Class.top _), by simp; nlinarith⟩
  refine ⟨⊥, fun j => ?_, by simp [Real.exp_nonneg]⟩
  obtain p | p := lt_or_ge 0 j
  · rw [h j p]; exact v.vanishes_of_le (Class.bot _) (Class.bot _) le_rfl
  · exact (v.vanishes_zero (Class.bot _)).mono (le_def.2 fun g => by simp [p.trans l]) le_rfl le_rfl (Class.bot _)

theorem cons (h : GradedAt v ρ E c N A W) (k : Nearly v E g N' A' C) (g0 : 0 ≤ g) (step : max (1 - g) 0 + g * Real.exp ρ ≤ 1 + b)
    (s : v.const (N ⊓ N')) (r : R.Countable) (n : On R N) (a : On R A) (w : ∀ j, On R (W j)) (n' : On Rᶜ N') (a' : On Rᶜ A') (i : On Rᶜ C) :
    GradedAt v ρ E (c + b) (N ⊓ N') (A ⊔ A') fun j => N ⊓ N' ⊓ (W j ⊔ W (j - 1) ⊓ C) := fun t => by
  obtain ⟨U, d, u, o⟩ := On.exists_countable_family (S := Rᶜ) (X := ![N', A', C]) (by simp [Fin.forall_fin_succ, *])
  replace d := Set.subset_compl_comm.1 d
  replace h (t : ℝ) : ∃ B, (∀ j, v.Vanishes ((j - t) • E) (W j) B) ∧ exc B A ≤ Real.exp (c - ρ * t) * exc N A ∧ On Uᶜ B :=
    let ⟨_, h, l⟩ := h t; let ⟨B, h, e, o⟩ := exists_off h r u d a w; ⟨B, h, e ▸ l, o⟩
  obtain ⟨B₁, h₁, e₁, b₁⟩ := h t
  obtain ⟨B₀, h₀, e₀, b₀⟩ := h (t - 1)
  obtain ⟨Z, d, z, p⟩ := On.exists_countable_family (S := Uᶜ) (X := ![N, A, B₀, B₁]) (by simp [Fin.forall_fin_succ, On.mono _ d, n, a, b₀, b₁])
  replace o (i) := On.mono (o i) (Set.subset_compl_comm.1 d)
  obtain ⟨B', k, f, b'⟩ := k.off z (o 1) (o 2)
  have h₂ (j) := (h₀ j).mono (E' := (j - t) • E) (le_def.2 fun u => by
    simp only [Divisor.smul_apply]; exact mul_le_mul_of_nonneg_right (by grind) (E.nonneg u)) le_rfl le_rfl (h₀ 0).1
  replace h₁ (j) := (h₁ j).inf (h₂ j)
  simp only [inf_idem] at h₁
  replace e₁ := (excess_mono₃ (inf_le_left (b := B₀)) le_rfl).trans e₁
  have f₁ := Class.sup _ (h₁ 0).1 k.1
  replace b₀ : On Z B₀ := p 2
  replace b₁ : On Z B₁ := p 3
  refine ⟨N ⊓ N' ⊓ ((B₁ ⊓ B₀ ⊔ B') ⊓ B₀), fun j => (v.vanishes_of_le s (v.const_le s) le_rfl).inf ?_, ?_⟩
  · rw [← inf_idem (W j ⊔ _)]
    refine .inf (((h₁ j).mono le_rfl le_rfl le_sup_left f₁).sup (((h₁ (j - 1)).mul k ⟨Z, Class.inf _ b₁ b₀, o 2⟩).mono (le_def.2 fun u => ?_)
      le_rfl le_rfl f₁)) ((h₂ j).sup ((h₀ (j - 1)).mono (by simp) inf_le_left le_rfl (h₀ 0).1))
    simp only [Divisor.smul_apply, Divisor.add_apply, ← add_one_mul]
    exact mul_le_mul_of_nonneg_right (by grind) (E.nonneg u)
  refine (excess_mono₃ (inf_le_inf_left _ (inf_le_inf_left _ le_sup_left)) le_rfl).trans <| (excess_product_sup_le_add (N := N) (A := A) (B₀ := B₀) (B₁ := B₁ ⊓ B₀)
    (N' := N') (A' := A') (p 0) (p 1) b₀ (Class.inf _ b₁ b₀) (o 0) (o 1) b' inf_le_right).trans ?_
  have := exc_nonneg N A; have := exc_nonneg N' A'; have := exc_nonneg (B₁ ⊓ B₀) A
  have := sub_nonneg.2 (excess_mono₃ (inf_le_right (a := B₁) (b := B₀)) (le_refl A))
  calc _ ≤ ((1 - g) * exc (B₁ ⊓ B₀) A + g * exc B₀ A) * exc N' A' := by grw [f]; linarith
    _ ≤ (max (1 - g) 0 + g * Real.exp ρ) * (Real.exp (c - ρ * t) * (exc N A * exc N' A')) := by
      grw [mul_le_mul (le_max_left (1 - g) 0) e₁ ‹_› (le_max_right ..), e₀, mul_sub_one, ← sub_add, Real.exp_add]; linarith
    _ ≤ _ := by grw [step, add_comm 1, Real.add_one_le_exp, excess_inf_sup_of_on_compl₂ n a n' a', add_sub_right_comm, Real.exp_add]; linarith

end GradedAt

namespace Graded

theorem mono (h : Graded v E c N A W) : c ≤ c' → W' ≤ W → Graded v E c' N A W' := GradedAt.mono h

theorem nearly (h : Graded v E c N A W) (j t) : Nearly v ((j - t) • E) (Real.exp (c - t)) N A (W j) := by simpa using GradedAt.nearly h j t

theorem nil : (∀ j > 0, W j = ⊥) → Graded v E 0 ⊤ ⊥ W := GradedAt.nil zero_le_one

theorem cons (h : Graded v E c N A W) (k : Nearly v E g N' A' C) (g0 : 0 ≤ g) (s : v.const (N ⊓ N')) (r : R.Countable) (n : On R N) (a : On R A)
    (w : ∀ j, On R (W j)) (n' : On Rᶜ N') (a' : On Rᶜ A') (i : On Rᶜ C) :
    Graded v E (c + 3 * g) (N ⊓ N') (A ⊔ A') fun j => N ⊓ N' ⊓ (W j ⊔ W (j - 1) ⊓ C) :=
  GradedAt.cons h k g0 (by grw [Real.exp_one_lt_three, max_le (sub_le_self 1 g0) zero_le_one, mul_comm]) s r n a w n' a' i

end Graded
end SteinbergRankThree.Gauss.Cell
