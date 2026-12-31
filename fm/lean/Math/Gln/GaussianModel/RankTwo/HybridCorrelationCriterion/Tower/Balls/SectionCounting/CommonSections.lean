import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.Tower.Balls.SectionCounting.Colength

namespace RankTwoForms.Hybrid
open GaussianFoundations GaussianFoundations.Galois Maass Filter
variable {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] [∀ n, Complete (Ω n)] {ι : Type} [Fintype ι] [Nonempty ι] {𝓕 : Varieties Ω ι}
  {N A C X Y : ∀ n, (Ω n).Sub Unit}

theorem LevelIn.vol_add_le (h : LevelIn 𝓕 N A N) (x : LevelIn 𝓕 N A X) (y : LevelIn 𝓕 N A Y) (c : LevelIn 𝓕 N A C) (cx : C ≤ X) (cy : C ≤ Y) :
    letI cls (Z : ∀ n, (Ω n).Sub Unit) := NS.cls 𝓕 fun n => sys (Z n) (A n)
    cls N ≤ cls (X ⊔ Y) → cls X + cls Y ≤ cls N + cls C → (cls X).vol + (cls Y).vol ≤ (cls N).vol + (cls C).vol := by
  intro coprime product
  let Z := ![N, X, Y, C]
  have z (a) : LevelIn 𝓕 N A (Z a) := by fin_cases a <;> assumption
  obtain ⟨T, κ, t, null, count, -⟩ := exists_counted (fun a => (z a).toLevel) (Classical.arbitrary _) (fun _ _ _ => True) (by simp)
  choose P B S _ o p b e using fun n => (T n).exists_apart fun a : Option _ => a.elim (A n) (Z · n)
  have eq {Z : ∀ n, (Ω n).Sub Unit} (z : ∀ n, On (S n) (Z n)) : (fun n => sys ((Z ⊓ P) n) ((A ⊔ B) n)) = T * fun n => sys (Z n) (A n) :=
    funext fun n => (sys_mul (z n) (o n none) (p n) (b n)).symm.trans (e n ▸ mul_comm ..)
  have i (a) : 𝓕.IsSubsystem N A (Z a) 1 := (z a).share ▸ (z a).isSubsystem
  have cls {Z} (z : ∀ n, On (S n) (Z n)) (i : 𝓕.IsSubsystem N A Z 1) : clsMod 𝓕 (A ⊔ B) (Z ⊓ P) = clsMod 𝓕 A Z := by
    rw [clsMod, eq z, NS.cls_mul t (i.rational h.toLevel.rational one_pos), null, zero_add]
  have k (a) : CountedIn 𝓕 (N ⊓ P) (A ⊔ B) (Z a ⊓ P) κ := ⟨eq (o · (some a)) ▸ count a, mul_one (1 : ℝ) ▸ (i a).mul
    (Varieties.Over.isSubsystem (funext e ▸ t.over)) (.of_forall fun n => ⟨S n, ⟨o n (some 0), o n none, o n (some a)⟩, p n, b n, p n⟩)⟩
  have f (a) := cls (o · (some a)) (i a)
  obtain ⟨R⟩ : Nonempty (Relations 𝓕 (N ⊓ P) (A ⊔ B) κ) := (k 0).relations
  have l := R.le_co_inf (k 3) (k 1).ideal.within (k 2).ideal.within (.of_forall (inf_le_inf_right P cx)) (.of_forall (inf_le_inf_right P cy)) (by
    rw [show Z 1 ⊓ P ⊔ Z 2 ⊓ P = (Z 1 ⊔ Z 2) ⊓ P from funext fun n => ((On.indep_compl (o n (some 1)) (p n)).sup_inf (On.indep_compl (o n (some 2)) (p n))).symm,
      cls (Z := Z 1 ⊔ Z 2) (fun n => Class.sup _ (o n (some 1)) (o n (some 2))) ((i 1).sup (i 2))]
    exact ((congrArg₂ _ (f 1) (f 2)).trans_le product).trans (add_le_add coprime (f 3).ge))
  have g (a) := (R.co_eq (k a)).trans congr(NS.vol $(f 0) - NS.vol $(f a))
  have := R.co_modular (k 1).ideal.within (k 2).ideal.within
  rw [← R.co_eq (k 3)] at l
  change (clsMod 𝓕 A (Z 1)).vol + (clsMod 𝓕 A (Z 2)).vol ≤ (clsMod 𝓕 A (Z 0)).vol + (clsMod 𝓕 A (Z 3)).vol
  simp only [Option.elim] at g
  linarith [g 1, g 2, g 3, R.co_nonneg (Z 1 ⊓ P ⊔ Z 2 ⊓ P)]

end RankTwoForms.Hybrid
