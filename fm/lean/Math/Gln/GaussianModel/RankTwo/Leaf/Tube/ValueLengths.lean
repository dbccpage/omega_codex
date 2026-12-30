import Gln.GaussianModel.RankTwo.Foundations.TensorProducts.Length
import Gln.GaussianModel.RankTwo.Foundations.ValuedFields.Generators
import Gln.GaussianModel.RankTwo.Foundations.ValuedFields.ArtinReesKrull

noncomputable section
namespace RankTwoForms.Leaf.Tube
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField

variable {K : Lin} [Tensor K] [ValuedField K] {ι : Type} [Finite ι] {I J : K.Mod Unit} {L M Γ Z : K.Mod ι} {B Y Y' : K.Sub ι} {A R : K.Sub Unit}
  {S : Set Site} {s t h H D : ℝ}

theorem len_twist_values (M : K.Mod ι) (B : K.Sub ι) (p : 0 ≤ t) (w : M ≲ ball 0 := by within) : len M (twist t M ⊔ sub B) = t * exc (span M) B := by
  rw [← fibreRank_sup_sub M B, ← len_twist_eq_fibreRank _ p, Hom.map_sup, twist_sub, len_sup_of_le le_sup_right]

theorem len_sup_pow (w : M ≲ Z) (m : Lies S M) (z : Lies S Z) (r : On Sᶜ R) : len M (Z ⊔ sub (R.pow ι)) = (1 - rk R) * len M Z := by
  have : frk (ball 0 ⊔ sub R) = 1 - rk R := by rw [fibreRank_sup_sub _ R]; simp [exc]
  have e := sup_sub_smul_sup_sub (I := ball 0) (A := R) (Y := Z) (B := ⊥)
  simp only [sub_eq_bot.2 rfl, sup_bot_eq, bot_sup_eq, ball_smul, twist_zero] at e
  rw [← this, ← len_smul_right (ball 0 ⊔ sub R) M Z, e, len_inf_of_le, sup_smul_eq, ball_smul, twist_zero, len_sup_of_le]
  · exact le_sup_of_le_right (by rw [sub_smul_eq, sub_le_sub_iff_le]; exact inf_le_right)
  · rw [← span_le_iff, span_smul]; exact inf_le_inf w.span_le (by simp)

theorem len_smul_values (w : I ≲ J) (b : M ≲ ball 0) (m : Lies S M) (k : On S B) (i : Lies Sᶜ I) (j : Lies Sᶜ J) (a : On Sᶜ A) :
    len (I • M) (J • M ⊔ sub (B ⊔ A.pow ι)) = len I (J ⊔ sub A) * exc (span M) B := by
  rw [← fibreRank_sup_sub M B, ← len_smul_left I (J ⊔ sub A) (M ⊔ sub B), sup_sub_smul_sup_sub, len_inf_of_le, smul_sup_eq, len_sup_of_le]
  · exact le_sup_of_le_right (by rw [smul_sub_eq, sub_le_sub_iff_le]; exact inf_le_left.trans le_sup_left)
  · rw [← span_le_iff, span_smul]
    exact inf_le_inf (by simp) (by gcongr; exact le_sup_of_le_left w.span_le)

theorem len_le_add_of (Γ : K.Mod ι) (w : M ≲ Z) (w' : Γ ≲ Z) : len M Z ≤ len M (Γ ⊔ Z) + len Γ Z := by
  rw [← len_sup_eq M Γ Z]; exact len_mono_left le_sup_left Z

theorem len_inf_sub_le (Y Y' : K.Sub ι) (p : 0 ≤ t) (l : twist t M ≤ Z) (w : M ≲ ball 0) : len (M ⊓ sub Y) Z ≤ len (M ⊓ sub Y') Z + t * exc Y Y' := by
  have : M ≲ Z := ⟨t, l⟩
  grw [len_le_add_of (M := M ⊓ sub Y) (Z := Z) (M ⊓ sub Y') (by within) (by within), add_comm, len_le_mul_excess (Y := M ⊓ sub Y) (A := Y') p
    (le_sup_of_le_right ((twist_le_twist le_rfl inf_le_left).trans l)) (le_sup_of_le_left (inf_le_inf_right _ inf_le_left)) (by within)]
  gcongr; simp

theorem len_values_le (B : K.Sub ι) (l : Γ ≤ M) (p : 0 ≤ s) (u : s ≤ t) (w : M ≲ ball 0) :
    t * len Γ (twist s M ⊔ sub B) ≤ s * len Γ (twist t M ⊔ sub B) := by
  obtain rfl | q := p.eq_or_lt
  · simp [twist_zero, len_of_le (le_sup_of_le_left l)]
  have e {s} (p : 0 ≤ s) : len Γ (twist s M ⊔ sub B) = s * exc (span M) B - len M (Γ ⊔ sub B ⊔ twist s M) := by
    rw [← len_twist_values M B p, len_eq_of_le_left l (twist s M ⊔ sub B), sup_right_comm, sup_assoc]; ring
  have := len_sup_twist_div_anti M (Γ ⊔ sub B) q u
  rw [div_le_div_iff₀ (by linarith) q] at this
  rw [e p, e (p.trans u)]; linarith

theorem loss_le (l : twist h M ≤ L) (u : twist h L ≤ M) (p : 0 ≤ H) (a : 2 * H ≤ D) (b : 4 * h ≤ D) (w : M ≲ ball 0) (f : span M = ⊤) (m : Lies S M)
    (y : On S Y) (k : On S B) (r : On Sᶜ R) :
    D * len (L ⊓ sub (Y ⊔ R.pow ι)) (twist H L ⊔ sub (B ⊔ R.pow ι)) ≤ 2 * H * (1 - rk R) * len (M ⊓ sub Y) (twist D M ⊔ sub B) := by
  have : L ≲ M := ⟨h, u⟩
  have c := len_values_le (Γ := L ⊓ sub (Y ⊔ R.pow ι)) (t := D / 2) (B ⊔ R.pow ι) inf_le_left p (by linarith) (by within)
  suffices len (L ⊓ sub (Y ⊔ R.pow ι)) (twist (D / 2) L ⊔ sub (B ⊔ R.pow ι)) ≤ (1 - rk R) * len (M ⊓ sub Y) (twist D M ⊔ sub B) by nlinarith
  have e := smul_inf_sub (I := ball 0 ⊔ sub R) (Y := M) (X := Y)
  rw [sup_smul_eq, sup_smul_eq] at e
  simp only [ball_smul, twist_zero, sub_smul_eq, f, top_inf_eq] at e
  rw [← len_sup_pow (M := M ⊓ sub Y) (Z := twist D M ⊔ sub B) (by within) (by sites) (by sites) r,
    ← len_twist h (L ⊓ sub (Y ⊔ R.pow ι)) (twist (D / 2) L ⊔ sub (B ⊔ R.pow ι)), ← len_sup_of_le (Y := M ⊓ sub Y) le_sup_right]
  refine len_mono ?_ ?_ (by within)
  · rw [Hom.map_inf, twist_sub, Hom.map_sup]
    calc _ ≤ (M ⊔ sub (R.pow ι)) ⊓ (sub Y ⊔ sub (R.pow ι)) := inf_le_inf_right _ (le_sup_of_le_left u)
      _ ≤ _ := by rw [← inf_sup_assoc_of_le _ le_sup_right, ← e, sup_assoc]; gcongr; simp
  · simp only [Hom.map_sup, twist_sub, ← sup_assoc]
    refine sup_le_sup_right (sup_le_sup_right ?_ _) _
    grw [← l, twist_twist, twist_twist]; exact twist_le_twist (by linarith) le_rfl

end RankTwoForms.Leaf.Tube
