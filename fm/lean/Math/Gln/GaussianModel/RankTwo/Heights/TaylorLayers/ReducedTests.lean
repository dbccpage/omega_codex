import Gln.GaussianModel.RankTwo.Square.FarImages.ExcessLaws
import Gln.GaussianModel.RankTwo.Square.Division.KernelIsomorphism
import Gln.GaussianModel.MaassForms.RichFields.SiteRelations

noncomputable section
namespace RankTwoForms.Heights.Thick
open GaussianFoundations GaussianFoundations.Sheaf GaussianFoundations.Integers GaussianFoundations.Places GaussianFoundations.Graphs GaussianFoundations.Crossings Lin.Sub Filter Topology MeasureTheory Square Square.Far Maass
variable {L : Lin} [World L] [Sheaves L] [Places L] {ι : Type} [Finite ι] {S T : Set Site} {X Z : L.Sub ι} {P E E' K : L.Sub Unit}

theorem excTo_pow_sup (z : On Sᶜ Z) (p : On S P) (e : On S E) (v a) :
    excessUpToDepth (P.pow ι) (Z ⊔ E.pow ι) v a = (Nat.card ι - rk Z) * excessUpToDepth P E v a := by
  obtain n | pos := le_total a 0; simp [excessUpToDepth_of_nonpos _ _ _ n]
  refine of_isClosed_of_bdl_on Z z (isClosed_eq (by fun_prop) (by fun_prop)) fun Z bz z => ?_
  refine of_isClosed_of_bdl_on P p (isClosed_eq (by fun_prop) (by fun_prop)) fun P bp p => ?_
  refine of_isClosed_of_bdl_on E e (isClosed_eq (by fun_prop) (by fun_prop)) fun E be e => ?_
  have len {I : L.Sheaf Unit} (i : Lies S I) : lenTo (sheaf Z ⊔ I.pow ι) v a = rk Z * a + (Nat.card ι - rk Z) * lenTo I v a := by
    rw [← lenTo_sheaf bz v pos, ← sub_eq_iff_eq_add', lenTo, lenTo, ← integral_sub (integrableOn_sub_tail ..) (integrableOn_sub_tail ..)]
    simp only [lenTo, ← integral_const_mul, tail_sup_pow (Lies.apart_compl i (lies_sheaf z)), tail_sheaf, sheafCorank_sheaf bz]
    congr! 2; simp; ring
  have c : Bdl (Z ⊔ E.pow ι) := by in_class
  have m : sheaf Z ⊔ (sheaf E).pow ι ≤ _ := le_sheaf c (by simp [bz, be])
  have h₁ := lenTo_sup_sub_le m ((sheaf P).pow ι) v a
  have h₂ : lenTo (sheaf Z ⊔ (sheaf E).pow ι ⊔ (sheaf P).pow ι) v a ≤ lenTo (sheaf (Z ⊔ E.pow ι) ⊔ (sheaf P).pow ι) v a := by gcongr
  rw [lenTo_sheaf c v pos, len (lies_sheaf e), lenTo_sheaf be v pos] at h₁
  rw [sup_assoc, ← Lin.Sub.pow_sup, len ((Lies S).sup (lies_sheaf e) (lies_sheaf p))] at h₁ h₂
  rw [excTo_eq (by in_class) c v pos, excTo_eq bp be v pos, sheaf_pow bp, sup_comm, sup_comm (sheaf P)]
  rw [rk_sup_pow (On.indep_compl e z).symm] at h₁ ⊢
  apply le_antisymm <;> linarith

variable {Θ : Integers.Theta L} (Q : Square Θ) [Q.Crossings] (x : PrimePlace L) (θ : ℝ)

theorem reductionRankModulo_le_add_rankModulo (V X Z Y : L.Sub ι) : Q.reductionRankModulo x θ V (Z ⊔ Y) ≤ Q.reductionRankModulo x θ X (Z ⊔ Y) + exc V (X ⊔ Y) + Q.loss x θ X Y := by
  grw [Q.reductionRankModulo_triangle x θ V (X ⊔ Y), Q.reductionRankModulo_sup_le, Q.reductionRankModulo_of_le x θ (le_sup_right (b := Y)), Q.reductionRankModulo_le_excess x θ V]; linarith

variable (z : On Sᶜ Z)
include z

theorem reductionRankModulo_pow_sup (p : On S P) (e : On S E) : Q.reductionRankModulo x θ (P.pow ι) (Z ⊔ E.pow ι) = (Nat.card ι - rk Z) * Q.reductionRankModulo x θ P E := by
  rw [reductionRankModulo, excTo_pow_sup z p e, reductionRankModulo, mul_div_assoc]

theorem loss_pow_sup (p : On S P) (e : On S E) : Q.loss x θ (P.pow ι) (Z ⊔ E.pow ι) ≤ Nat.card ι * Q.loss x θ P E := by
  have := mul_nonneg (rk_nonneg Z) (Q.loss_nonneg x θ P E)
  simp only [loss, exc, reductionRankModulo_pow_sup Q x θ z p e] at this ⊢
  rw [sup_left_comm, ← Lin.Sub.pow_sup, rk_sup_pow (by sites), rk_sup_pow (by sites)]; linarith

theorem reductionRankModulo_kernel (e : On S E) (e' : On S E') (X) :
    Q.reductionRankModulo x θ X (Z ⊔ E'.pow ι) ≤ Q.reductionRankModulo x θ X (Z ⊔ E.pow ι) + Nat.card ι * Q.reductionRankModulo x θ E E' := by
  have h : Q.loss x θ (E.pow ι) Z = 0 ∨ ∀ X Y : L.Sub ι, Q.reductionRankModulo x θ X Y = 0 := by
    obtain l | p := le_or_gt (θ * Q.unit x) 0
    · exact .inr fun _ _ => by simp [reductionRankModulo, excessUpToDepth_of_nonpos _ _ _ l]
    have t := pos_of_mul_pos_left p (Crossings.unit_nonneg x)
    have := loss_pow_sup Q x θ z e (On S).bot
    rw [loss.eq_1 Q x θ E, Q.reductionRankModulo_of_ge _ _ (pos_of_mul_pos_right p t.le) t bot_le] at this
    exact .inl (le_antisymm (by simpa [rk_bot] using this) (by simp))
  have n := Q.reductionRankModulo_nonneg x θ E E'
  obtain h | h := h
  · grw [Q.reductionRankModulo_triangle x θ X (E.pow ι ⊔ Z), Q.reductionRankModulo_sup_le, h, reductionRankModulo_pow_sup Q x θ z e e', Q.reductionRankModulo_of_le x θ (le_sup_left (a := Z)), sup_comm]
    nlinarith [rk_nonneg Z]
  · rw [h, h]; positivity

theorem reductionRankModulo_restrict (l : T ⊆ S) (p : On T P) (e : On S E) (k : On Tᶜ K) (o : On Tᶜ X) : rk P * Q.reductionRankModulo x θ X (Z ⊔ K.pow ι) ≤
    Q.reductionRankModulo x θ (X ⊓ P.pow ι) (Z ⊔ E.pow ι) + Nat.card ι * (Q.loss x θ P E + exc (P ⊓ E) K) := by
  have q := On.mono p l
  have : exc (P.pow ι ⊓ (Z ⊔ E.pow ι)) ((Z ⊔ K.pow ι) ⊓ P.pow ι) ≤ Nat.card ι * exc (P ⊓ E) K := by
    grw [excess_inf_le₂, excess_eq_zero₂.2 (inf_le_left (a := P.pow ι)), Multiply.pow_inf_mark q e z, sup_comm Z, excess_sup_sup,
      excess_eq_zero₂.2 (inf_le_left (a := Z)), inf_comm]
    simp
  grw [← Q.reductionRankModulo_inf_pow x θ o (by sites) p, Q.reductionRankModulo_triangle x θ _ (P.pow ι ⊓ (Z ⊔ E.pow ι)), Q.reductionRankModulo_inf_le x θ _ (P.pow ι),
    Q.reductionRankModulo_of_le x θ (inf_le_right (a := X)), loss_pow_sup Q x θ z q e, Q.reductionRankModulo_le_excess x θ (P.pow ι ⊓ _), this]
  linarith

end RankTwoForms.Heights.Thick
