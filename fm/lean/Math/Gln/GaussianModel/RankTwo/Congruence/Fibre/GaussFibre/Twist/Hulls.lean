import Gln.GaussianModel.RankTwo.Foundations.LangtonValuedLattices.HallLemma.Product
import Gln.GaussianModel.RankTwo.Foundations.LangtonValuedLattices.HullAtDepth

noncomputable section
namespace RankTwoForms.Congruence.Fibre.Twist
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField
variable {K : Lin} [Tensor K] [ValuedField K] {P : Type} {M Y J G G₀ G₁ : K.Mod Unit} {A B : P → K.Sub Unit} {S : Set Site} {τ θ Λ x y e : ℝ} (w : Weight P)

theorem lenHull_exchange {B C : P → K.Mod Unit} (i : Y ≤ M) (b : ∀ z, C z ≤ B z) (u : M ≲ᵤ C) (l : 0 ≤ Λ) :
    w.lenHull Λ M B + w.lenHull Λ Y C ≤ w.lenHull Λ M C + w.lenHull Λ Y B := by
  refine sub_le_iff_le_add.1 (w.le_lenHull fun J j v => sub_le_comm.1 (w.le_lenHull fun U k v' => ?_))
  have u' := u.mono b
  have h := w.lenShare_mono (B := fun z => B z ⊔ U) (C := fun z => C z ⊔ U ⊓ J) (fun z => sup_le_sup (b z) inf_le_left) (le_refl J)
    (u.of_within j.within).sup_left
  have p := w.lenHull_le Λ B (sup_le j (k.trans i)) (by within) u'
  have q := w.lenHull_le Λ C (inf_le_of_left_le (b := J) k) (by within) (u.of_within i.within)
  rw [w.lenShare_quot inf_le_right C (u.of_within j.within)] at h
  rw [w.lenShare_sup B J U (u'.of_within (by within)), sup_comm] at p
  rw [len_inf_eq Y U J, inf_of_le_right k] at q
  linarith [len_eq_of_le_left (k.trans i) J, mul_le_mul_of_nonneg_left h l]

theorem lenHull_deeper (i : Y ≤ M) (A : P → K.Sub Unit) (p : 0 < τ) (q : τ ≤ θ) (l : 0 ≤ Λ) :
    w.lenHull Λ Y (vanish M A fun _ => τ) / τ ≤ w.lenHull Λ Y (vanish M A fun _ => θ) / θ := by
  have : ConvexOn ℝ .univ fun θ => w.lenHull Λ Y (vanish M A fun _ => θ) :=
    convexOn_of_monotone_midpoint convex_univ (fun _ _ _ _ h => w.lenHull_mono le_rfl le_rfl fun _ => vanish_le_vanish h) fun x _ t q => by
      have e (x) : w.lenHull Λ (twist t Y) (vanish M A fun _ => x + t) = w.lenHull Λ Y (vanish M A fun _ => x) := by
        simpa using w.lenHull_twist t Λ Y (vanish M A fun _ => x)
      linarith [e x, e (x + t), lenHull_exchange w (B := vanish M A fun _ => x + t) (C := vanish M A fun _ => x + t + t) (twist_le Y q)
        (fun _ => vanish_le_vanish (by linarith)) (by within_all) l]
  simpa [w.lenHull_vanish_zero Λ i A] using this.secant_mono (a := 0) trivial trivial trivial p.ne' (p.trans_le q).ne' q

variable [HasLim A] (a : ∀ z, On S (A z)) (b : ∀ z, On Sᶜ (B z)) (ex : ∀ z, exc (span M) (A z) = x) (ey : ∀ z, exc (span G) (B z) = y)
  (bM : M ≲ ball 0) (bG : G ≲ ball 0) (oM : Lies S M) (oG : Lies Sᶜ G) (l : 0 ≤ Λ) (py : 0 ≤ y)
include a b ex ey bM bG oM oG l py

theorem mul_lenHull_quot (i : Y ≤ M) (j : J ≤ M) (g : G₀ ≤ G) (τ : ℝ) (oY : Lies S Y := by sites) (oJ : Lies S J := by sites) (o : Lies Sᶜ G₀ := by sites) :
    y * w.lenHull Λ Y (fun z => vanish M A (fun _ => τ) z ⊔ J) ≤
      w.lenHull Λ (Y * G₀) (fun z => vanish (M * G) (fun z => A z ⊔ B z) (fun _ => τ) z ⊔ J * G) + Λ * ((w fun z => len G (G₀ ⊔ vanish G B (fun _ => τ) z)) * x) := by
  have := w.mul_lenHull_le_smul a b y Λ (le_sup_of_le_left (b := twist (-τ) J) i) g.within (fun _ => τ) fun _ => 0
  rw [← mul_eq_smul, ← mul_eq_smul, mul_comm G₀, mul_comm G, sup_mul_eq] at this
  simpa [ex, ey, sup_of_le_left (span.mono j), vanish_def, sup_right_comm] using this

theorem two_hulls_le (i : Y ≤ M) (j : J ≤ M) (g₀ : G₀ ≤ G) (g₁ : G₁ ≤ G) (p : 0 < τ) (q : τ ≤ θ) (oY : Lies S Y := by sites) (oJ : Lies S J := by sites)
    (o₀ : Lies Sᶜ G₀ := by sites) (o₁ : Lies Sᶜ G₁ := by sites) :
    y * (w.lenHull Λ J (vanish M A fun _ => τ) + w.lenHull Λ Y fun z => vanish M A (fun _ => τ) z ⊔ J) ≤
      τ * (w.lenHull Λ (J * G₀ ⊔ Y * G₁) (vanish (M * G) (fun z => A z ⊔ B z) fun _ => θ) / θ) +
        Λ * x * ((w fun z => len G (G₀ ⊔ vanish G B (fun _ => τ) z)) + w fun z => len G (G₁ ⊔ vanish G B (fun _ => τ) z)) := by
  have u := mul_lenHull_quot w a b ex ey bM bG oM oG l py j bot_le g₀ τ
  have v := mul_lenHull_quot w a b ex ey bM bG oM oG l py i j g₁ τ
  simp only [bot_mul_eq, sup_bot_eq] at u
  have k : J * G₀ ⊔ Y * G₁ ≤ M * G := sup_le (by gcongr) (by gcongr)
  have d := (div_le_iff₀' p).1 (lenHull_deeper w k (fun z => A z ⊔ B z) p q l)
  set V := vanish (M * G) (fun z => A z ⊔ B z) fun _ => τ
  have : J * G₀ ⊔ Y * G₁ ≲ᵤ V := .vanish (by fun_prop) k.within
  linarith [w.lenHull_add_quot Λ (le_sup_left (a := J * G₀) (b := Y * G₁)) V, w.lenHull_mono (le_refl Λ) (le_sup_right (a := J * G₀) (b := Y * G₁))
    (fun z => sup_le_sup_left (show J * G₀ ≤ J * G by gcongr) (V z))]

end RankTwoForms.Congruence.Fibre.Twist
