import Gln.GaussianModel.Ramanujan.Descent.LargeModules
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations

namespace RamanujanBound.Descent

open CategoryTheory Finset Axes

variable {n : ℕ} {J : Fin n → Finset (Fin n)}

theorem prod_blocks {A : Type*} [CommRing A] {u : Fin n → A} (z : ∀ i, u i * u i = 0) (h : ∀ v, v ∈ J v) :
    ∃ N > 0, ∏ v, (1 - ∏ i ∈ J v, (1 - u i)) = N • ∏ i, u i := by
  refine ⟨#{p ∈ Fintype.piFinset J | p.Injective}, card_pos.2 ⟨id, by simpa [Function.injective_id]⟩, ?_⟩
  simp only [prod_one_sub_ordered (J _), sub_sub_cancel, prod_univ_sum, ← sum_const, sum_filter, prod_mul_distrib]
  refine sum_congr rfl fun p _ => ?_
  split_ifs with i
  · rw [i.bijective_of_finite.prod_comp]
    let S := MulAction.stabilizerSubmonoid A (∏ i, u i)
    refine (mul_comm ..).trans (S.prod_mem fun _ _ => S.prod_mem fun j _ => ?_)
    change (1 - u j) * _ = _
    rw [← mul_prod_erase _ _ (mem_univ j), ← mul_assoc, sub_mul, z]; ring
  · obtain ⟨a, b, e, ne⟩ := Function.not_injective_iff.1 i
    rw [← prod_sdiff (subset_univ {a, b}), prod_pair ne, e, z, mul_zero, zero_mul]

theorem sum_blocks {G : Type*} [AddCommGroup G] {F : Fin n → G} {φ : G → ℝ} (z : ∀ i g, φ g + φ (g + F i + F i) = 2 * φ (g + F i)) (h : ∀ v, v ∈ J v) :
    |∑ I : Finset (Fin n), (-1 : ℤ) ^ #I • φ (∑ i ∈ I, F i)| ≤ |∑ I : Finset (Fin n), (-1 : ℤ) ^ #I • φ (∑ v ∈ I, ∑ i ∈ J v, F i)| := by
  let t (g : G) : AddMonoidAlgebra ℤ G := .single g 1
  obtain ⟨l, hl⟩ : ∃ l : AddMonoidAlgebra ℤ G →+ ℝ, ∀ g, l (t g) = φ g := ⟨AddMonoidAlgebra.liftNC (Int.castAddHom ℝ) (φ ·.toAdd), by simp [t]⟩
  have mul a b : t a * t b = t (a + b) := by simp [t]
  have prod (F : Fin n → G) I : ∏ i ∈ I, t (F i) = t (∑ i ∈ I, F i) := by simp [t]
  let K : Ideal (AddMonoidAlgebra ℤ G) := ⟨⟨⟨{x | ∀ y, l (y * x) = 0}, fun a b y => by rw [mul_add, map_add, a, b, add_zero]⟩, by simp⟩,
    fun c x a y => by rw [smul_eq_mul, ← mul_assoc, a]⟩
  obtain ⟨N, pos, e⟩ := prod_blocks (u := fun i => Ideal.Quotient.mk K (1 - t (F i))) (fun i => Ideal.Quotient.eq_zero_iff_mem.2 fun y => by
    induction y using AddMonoidAlgebra.induction_on with
    | add _ _ a b => rw [add_mul, map_add, a, b, add_zero]
    | smul _ _ a => rw [smul_mul_assoc, map_zsmul, a, smul_zero]
    | of g =>
      change l (t g * ((1 - t (F i)) * (1 - t (F i)))) = 0
      simp only [← mul_assoc, mul_sub, sub_mul, mul_one, one_mul, mul, map_sub, hl, ← add_assoc]; linarith [z i g]) h
  have k (F : Fin n → G) : l (∏ i, (1 - t (F i))) = ∑ I : Finset (Fin n), (-1 : ℤ) ^ #I • φ (∑ i ∈ I, F i) := by
    simp only [← hl, ← map_zsmul, ← map_sum, ← prod, prod_sub]; simp
  have := (Ideal.Quotient.eq (I := K) (x := ∏ v, (1 - t (∑ i ∈ J v, F i))) (y := N • ∏ i, (1 - t (F i)))).1 (by simpa [← prod] using e) 1
  rw [one_mul, map_sub, sub_eq_zero, map_nsmul, k, k] at this
  rw [this, abs_nsmul]; exact le_self_nsmul (abs_nonneg _) pos.ne'

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜]
  {r : ℕ} {𝔸 : Axes 𝒜 r} {R : Type} [Ring R] [BigLength R]

theorem abs_fibre_le (L : Fin n → 𝔸.Line) (h : ∀ v, v ∈ J v) {ζ : 𝔸.Mod R → ℝ} (add : TriAdditive ζ) (E : 𝔸.Mod R) :
    |∑ I : Finset (Fin n), (-1 : ℤ) ^ #I • ζ ((FinPart.map (𝔸.twist R (∑ i ∈ I, (L i).deg))).obj E)| ≤
      |∑ I : Finset (Fin n), (-1 : ℤ) ^ #I • ζ ((FinPart.map (𝔸.twist R (∑ v ∈ I, ∑ i ∈ J v, (L i).deg))).obj E)| := by
  let T g := (FinPart.map (𝔸.twist R g)).obj
  refine sum_blocks (φ := fun g => ζ (T g E)) (fun i g => ?_) h
  let A := T (g + (L i).deg) E
  let D : 𝔸.Mod R := ⟨_, (IsExt.biprod A.obj A.obj).fin₂ A.2 A.2⟩
  have e : IsExt (T g E) D (T (g + (L i).deg + (L i).deg) E) := FinPart.isExt_iff.2 ((𝔸.isExt_pair A.obj (L i).x_mem (L i).y_mem (L i).noZero).of_iso
    ((𝔸.twistAdd R _ _ g (add_neg_cancel_right ..)).app E.obj) (.refl _) ((𝔸.twistAdd R _ _ _ rfl).app E.obj))
  rw [← add e, add (FinPart.isExt_iff.2 (.biprod ..) : IsExt A D A), two_mul]

end RamanujanBound.Descent
