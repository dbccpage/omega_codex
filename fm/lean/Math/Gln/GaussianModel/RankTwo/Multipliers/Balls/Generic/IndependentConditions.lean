import Gln.GaussianModel.RankTwo.Multipliers.Balls.Local.LocalProportions
import Gln.GaussianModel.RankTwo.Multipliers.Balls.ExactPoints.Main
import Gln.GaussianModel.RankTwo.Multipliers.Balls.PointsWithModule.Proportions

noncomputable section
namespace RankTwoForms.Balls
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Surf Finset

variable {k : Lin} [Tensor k] [Complete k] [IsRich k] {S : Surf k} {ι : Type} [Fintype ι] {A : (Fun k).Sub Unit} {X : ι → (Fun k).Sub Unit}
  {I : ι → SubsystemClass (Fun k)} {α : S.SystemClass₂} {a : ι → S.SystemClass₂} {c x P : ℝ}

theorem count (f : S.Fixed (sys ⊤ A)) (const : ∀ i, S.V.const (X i)) (ideal : ∀ i, S.Ideal (I i)) (nef : Nef α) (pos : ∀ i, 0 ≼ a i) (rest : ∀ i, Nef (α - a i))
    (sum : ∑ i, a i ≼ α) (c0 : 0 < c) (x0 : 0 ≤ x) (P0 : 0 < P) (many : 4 ≤ c * Fintype.card ι) (deg : dot α (S.cls (sys ⊤ A)) ≤ P)
    (small : ∀ i, (S.exact (α - a i) (I i)).share (subsystemClassMk (X i) ⊤ A) ≤ c)
    (large : ∀ (s : Finset ι), ∀ i ∉ s, 3 * c ≤ (S.exact (α - a i) (I i)).share (subsystemClassMk (s.inf X) ⊤ A)) (lo : ∀ i, x ≤ dot (α - a i) (S.div (I i))) :
    Fintype.card ι * (c * x) ≤ 10 * P := by
  classical
  have q0 : (0 : ℝ) < Fintype.card ι := pos_of_mul_pos_right (by linarith) c0.le
  obtain ⟨t, t0, et⟩ : ∃ t : ℝ, 0 < t ∧ t * Fintype.card ι = 4 := ⟨4 / Fintype.card ι, by positivity, by field_simp⟩
  have tc : t ≤ c := le_of_mul_le_mul_right (et ▸ many) q0
  let Y (s : Finset ι) := subsystemClassMk (s.inf X) ⊤ A
  have y (s) : S.FixedSub (Y s) := ⟨SubsystemClass.over_subsystemClassMk.2 ⟨Class.finsetInf _ fun i _ => const i, le_top, Sys.over_sys.1 f.isOver⟩, by simpa [Y]⟩
  obtain ⟨w, n, ew⟩ : ∃ w : Finset ι → S.SystemClass₂, (∀ s, Nef (w s)) ∧ ∀ s, S.div (Y s) = S.cls (sys ⊤ A) - w s :=
    ⟨fun s => (Y s).share • S.cls (Y s).sub, fun s => (nef_cls _).smul (Y s).share_nonneg, fun s => by simp [Surf.div, Y]⟩
  have top (s) : dot α (w s) ≤ P := by
    have := (div_nonneg (y s)).dot nef
    simp [ew] at this; linarith
  obtain ⟨s, best⟩ := Finite.exists_max fun s => dot α (w s) + P * ((Y s).share + t * #s)
  have half : 2 ≤ t * #s := le_of_mul_le_mul_left (by
    have := best univ
    rw [card_univ, et] at this
    linear_combination this + top s + nef.dot_nonneg (n univ) + P * ((y s).isOver.share_le_one + (Y univ).share_nonneg)) P0
  have key (i) (m : i ∈ s) : c * x ≤ t * P + dot (w s) (a i) := by
    have le : Y s ≤ Y (s.erase i) := subsystemClassMk_le (inf_mono (erase_subset ..))
    have a₁ := best (s.erase i); have a₂ := SubsystemClass.share_mono le; have a₃ := (div_anti (y _) (y _) le).dot nef
    have a₄ := (localShare_le_of_le (ideal i) (y _) (y _) le).dot (rest i)
    have a₅ := (pos i).dot (n (s.erase i))
    rw [cast_card_erase_of_mem m] at a₁
    simp only [ew, dot_sub_right, dot_add_right, dot_smul_right, (ideal i).isExact (rest i) (y _), dot_zero_right] at a₃ a₄ a₅
    have b : (Y (s.erase i)).share - (Y s).share ≤ t := le_of_mul_le_mul_left (by linear_combination a₁ + a₃) P0
    have l := lo i
    generalize dot (α - a i) (S.div (I i)) = v at a₄ l
    have v0 := x0.trans l
    simp only [dot_sub_left, dot_comm (a i)] at a₄
    linear_combination a₄ + v * (b + tc + small i + large _ i (notMem_erase i s) + (S.exact (α - a i) (I i)).share_mono (y s).isOver
      (by simpa [Y] using (y {i}).isOver) (subsystemClassMk_le (inf_le m))) + c * l + a₁ + P * a₂ + a₅
  have a₁ := sum_le_sum key
  have a₂ := sum_le_univ_sum_of_nonneg (s := s) (f := fun i => dot (w s) (a i)) fun i => by simpa using (pos i).dot (n s)
  have a₃ := sum.dot (n s)
  simp only [sum_add_distrib, sum_const, nsmul_eq_mul] at a₁
  rw [dot_sum_right, dot_comm _ α] at a₃
  linear_combination 2 * (a₁ + a₂ + a₃ + top s + t * P * (Nat.cast_le (α := ℝ)).2 (card_le_univ s) + P * et) + c * x * ((Fintype.card ι : ℝ) * half + (#s : ℝ) * et) / 2

end RankTwoForms.Balls
