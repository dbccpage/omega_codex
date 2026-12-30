import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.FrobeniusIdentity.Expansion
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.FrobeniusIdentity.GlobalRecurrence

noncomputable section
namespace AutomorphicGLn.Converse
open Finset Filter

section
variable {ι A R : Type*} [LinearOrder ι] [AddCommMonoid A] [CommRing R] {g : A → R}

theorem Fr_linear {u v w : A} {c d : R} (H : ∀ b, g (b + u) = c * g (b + v) + d * g (b + w)) {s : Finset ι} {i : ι}
    (hi : i ∈ s) (x : ι → A) :
    Fr g s (x + Pi.single i u) = c * Fr g s (x + Pi.single i v) + d * Fr g s (x + Pi.single i w) := by
  induction s using Finset.induction_on_max generalizing x i with
  | empty => simp at hi
  | insert a s h ih =>
    simp only [Fr_insert _ _ h, add_right_comm x (Pi.single i u), add_right_comm x (Pi.single i v),
      add_right_comm x (Pi.single i w), Pi.add_apply]
    obtain rfl | hi := mem_insert.1 hi
    · simp only [Fr_add_single _ _ (notMem_of_lt h), Pi.single_eq_same, Pi.single_add, ← add_assoc, H]
      rw [sum_congr rfl fun j hj => ih hj _, sum_add_distrib, ← mul_sum, ← mul_sum]; ring
    · simp only [Pi.single_eq_of_ne (h i hi).ne', add_zero, ih hi, sum_add_distrib, ← mul_sum]; ring

theorem sum_sign_Fr [Fintype ι] (g : A → R) (x y : ι → A) :
    ∑ π : Equiv.Perm ι, (π.sign : ℤ) * Fr g univ (x ∘ π + y) = (Matrix.of fun i j => g (x i + y j)).det := by
  suffices ∀ s : Finset ι, ∑ π : Equiv.Perm ι, (π.sign : ℤ) * (∏ i ∈ sᶜ, g (x (π i) + y i)) * Fr g s (x ∘ π + y) =
    (Matrix.of fun i j => g (x i + y j)).det by simpa using this univ
  intro s
  induction s using Finset.induction_on_max with
  | empty => simp [Matrix.det_apply']
  | insert a s h ih =>
    simp only [Fr_insert _ _ h, mul_sub, sum_sub_distrib, mul_sum]
    rw [sum_comm, sum_eq_zero (s := s), sub_zero, ← ih]
    · refine sum_congr rfl fun π _ => ?_
      rw [← mul_prod_erase _ _ (mem_compl.2 (notMem_of_lt h)), compl_insert]; simp only [Pi.add_apply, Function.comp]; ring
    intro i hi
    have ne := (h i hi).ne
    refine sum_involution (fun π _ => π * Equiv.swap i a) (fun π _ => ?_) (by simp [ne]) (by simp) (by simp)
    have e : Fr g s (x ∘ ⇑(π * Equiv.swap i a) + y + Pi.single i ((x ∘ ⇑(π * Equiv.swap i a) + y) a)) =
        Fr g s (x ∘ π + y + Pi.single i ((x ∘ π + y) a)) := by
      refine Fr_congr fun c hc _ => congrArg g (sum_congr rfl fun j hj => ?_)
      by_cases e : j = i
      · simp [e]; abel
      · simp [e, Equiv.swap_apply_of_ne_of_ne e (h j (hc hj)).ne]
    have e' : ∏ j ∈ (insert a s)ᶜ, g (x ((π * Equiv.swap i a) j) + y j) = ∏ j ∈ (insert a s)ᶜ, g (x (π j) + y j) :=
      prod_congr rfl fun j hj => by rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne] <;> rintro rfl <;> simp [hi] at hj
    rw [e, e']; simp [ne]

end

namespace Frobenius

theorem exists_relation {X : Type*} {B : ℝ} (hB : 0 < B) {K : ℕ} (f : X → Fin K → ℂ)
    (H : ∀ x : Fin K → X, ‖(Matrix.of fun i => f (x i)).det‖ < B ^ K) :
    ∃ p : Fin K → ℂ, p ≠ 0 ∧ ∀ x, ‖∑ j, p j * f x j‖ ≤ B * ‖p‖ := by
  induction K with
  | zero => simpa using H Fin.elim0
  | succ K ih =>
    by_cases! h : ∀ x : Fin K → X, ‖(Matrix.of fun i j => f (x i) j.succ).det‖ < B ^ K
    · obtain ⟨p, ne, le⟩ := ih (fun x j => f x j.succ) h
      refine ⟨Fin.cons 0 p, fun e => ne (congrArg Fin.tail e), fun x => ?_⟩
      have : ‖p‖ ≤ ‖(Fin.cons 0 p : Fin (K + 1) → ℂ)‖ :=
        (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j => norm_le_pi_norm (Fin.cons 0 p : Fin (K + 1) → ℂ) j.succ
      grw [← this]; simpa [Fin.sum_univ_succ] using le x
    obtain ⟨x, hx⟩ := h
    let p (j : Fin (K + 1)) : ℂ := (-1) ^ j.val * (Matrix.of fun i l => f (x i) (j.succAbove l)).det
    have big : B ^ K ≤ ‖p‖ := hx.trans (by simpa [p] using norm_le_pi_norm p 0)
    refine ⟨p, norm_pos_iff.1 ((pow_pos hB K).trans_le big), fun z => ?_⟩
    grw [← big, ← pow_succ', ← (H (Fin.cons z x)).le, Matrix.det_succ_row_zero]
    exact le_of_eq (congrArg _ (sum_congr rfl fun j _ => mul_right_comm ..))

def IsStable (K : ℕ) (g : ℝ → ℂ) : Prop :=
  ∀ R : ℝ, ∃ B, ∀ᶠ l in atTop, ∀ x : Fin K → ℝ, (∀ i, |x i - l| ≤ R) → ‖Fr g univ x‖ ≤ B

def trace (g : ℝ → ℂ) (a : Additive TranslationCombination) : ℂ := act a.toMul g 0

variable {K : ℕ} {g : ℝ → ℂ}

theorem prod_δ {ι : Type*} (s : Finset ι) (x : ι → ℝ) : ∏ i ∈ s, δ (x i) = δ (∑ i ∈ s, x i) := by
  simp only [δ, ← map_prod, ofAdd_sum]

theorem IsStable.combine (H : IsStable K g) (a : Fin K → TranslationCombination) (R : ℝ) : ∃ B, ∀ᶠ l in atTop, ∀ x : Fin K → ℝ,
    (∀ i, |x i - l| ≤ R) → ‖Fr (trace g) univ fun i => .ofMul (δ (x i) * a i)‖ ≤ B := by
  obtain ⟨s, hs⟩ : ∃ s : Finset (Fin K), ∀ i ∉ s, ∃ y, a i = δ y := ⟨univ, by simp⟩
  induction s using Finset.induction generalizing a with
  | empty =>
    choose y hy using fun i => hs i (notMem_empty i)
    refine (H (R + ‖y‖)).imp fun B h => h.mono fun l h x hx => le_of_eq_of_le (congrArg _ (Fr_congr fun c _ _ => ?_))
      (h (x + y) fun i => ?_)
    · simp [hy, ← δ_add, trace, prod_δ]
    · grw [Pi.add_apply, add_sub_right_comm, abs_add_le, hx i, ← norm_le_pi_norm y i, Real.norm_eq_abs]
  | insert i s _ ih =>
    have e (b : TranslationCombination) (x : Fin K → ℝ) : (fun j => Additive.ofMul (δ (x j) * Function.update a i b j)) =
        (fun j => Additive.ofMul (δ (x j) * if j = i then 1 else a j)) + Pi.single i (.ofMul b) := by
      funext j; by_cases e : j = i <;> simp [e]
    rw [← Function.update_eq_self i a]
    induction a i using TranslationCombination.induction with
    | of y => exact ih _ fun j hj => by by_cases e : j = i; exacts [⟨y, by simp [e]⟩, by simpa [e] using hs j (by simp [e, hj])]
    | add b b' h h' =>
      obtain ⟨⟨B, h⟩, B', h'⟩ := And.intro h h'
      refine ⟨B + B', (h.and h').mono fun l h x hx => ?_⟩
      rw [e, Fr_linear (c := 1) (d := 1) (v := .ofMul b) (w := .ofMul b') (by simp [trace]) (mem_univ i), ← e, ← e, one_mul, one_mul]
      exact norm_add_le_of_le (h.1 x hx) (h.2 x hx)
    | smul c b h =>
      obtain ⟨B, h⟩ := h
      refine ⟨‖c‖ * B, h.mono fun l h x hx => ?_⟩
      rw [e, Fr_linear (c := c) (d := 0) (v := .ofMul b) (w := 0) (by simp [trace]) (mem_univ i), ← e, zero_mul, add_zero]
      exact norm_mul_le_of_le le_rfl (h x hx)

theorem IsStable.thin (H : IsStable K g) (hK : 0 < K) : IsThin K g := fun a R => by
  obtain ⟨B, H⟩ := H.combine a R
  obtain ⟨B', big, pos⟩ := (((tendsto_pow_atTop hK.ne').eventually_gt_atTop (∑ _π : Equiv.Perm (Fin K), B)).and
    (eventually_gt_atTop 0)).exists
  refine ⟨B', pos.le, (tendsto_natCast_atTop_atTop.eventually H).mono fun l H => ?_⟩
  obtain ⟨p, ne, le⟩ := exists_relation pos (fun (x : {x : ℝ // |x - l| ≤ R}) j => act (a j) g x) fun x => by
    have := sum_sign_Fr (trace g) (fun i => .ofMul (δ (x i))) fun j => .ofMul (a j)
    rw [show (Matrix.of fun i j => act (a j) g (x i)).det = _ from .trans (by congr 2; simp [trace]) this.symm]
    refine (norm_sum_le_of_le _ fun π _ => ?_).trans_lt big
    exact (norm_mul_le_of_le (r₁ := 1) (by obtain e | e := Int.units_eq_one_or π.sign <;> simp [e])
      (H (fun i => x (π i)) fun i => (x _).2)).trans_eq (one_mul B)
  refine ⟨(‖p‖⁻¹ : ℂ) • p, norm_smul_inv_norm ne, fun x hx => ?_⟩
  simpa [mul_assoc, ← mul_sum, inv_mul_le_iff₀' (norm_pos_iff.2 ne)] using le ⟨x, hx⟩

theorem IsStable.diagonal (H : IsStable K g) (a : TranslationCombination) :
    ∃ B, ∀ᶠ x : ℝ in atTop, ‖Fr (fun m : ℕ => act (a ^ m) g (m * x)) univ fun _ : Fin K => 1‖ ≤ B :=
  (H.combine (fun _ => a) 0).imp fun B h => h.mono fun x h =>
    le_of_eq_of_le (congrArg _ (Fr_congr fun c _ _ => by
      simp only [trace, toMul_sum, toMul_ofMul, prod_mul_distrib, prod_δ]; simp)) (h (fun _ => x) (by simp))

end Frobenius
end AutomorphicGLn.Converse
