import Gln.GaussianModel.RankTwo.Foundations.LangtonValuedLattices.HallLemma.AuxiliaryLattice
import Gln.GaussianModel.RankTwo.Foundations.LangtonValuedLattices.Minimiser
import Gln.GaussianModel.Foundations.Slopes.ConvexAnalysis

namespace RankTwoForms
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField

variable {K : Lin} [Tensor K] [ValuedField K] {P ι : Type} [Finite ι] {S : Set Site} {Z : K.Mod Unit} {M J X : K.Mod ι} {B C : P → K.Mod ι} {Λ Λ' y ε : ℝ}

protected theorem ValuedField.WithinAll.smul (u : M ≲ᵤ B) (Z : K.Mod Unit) (m : Apart Z M := by sites) (b : ∀ z, Apart Z (B z) := by sites) :
    Z • M ≲ᵤ fun z => Z • B z := u.imp fun t h z => ValuedField.smul_twist t Z M ▸ smul_le_right (h z) (by sites) (b z)

namespace Weight
variable (w : Weight P)

theorem lenHull_add_le_of_le (p : Λ ≤ Λ') (i : X ≤ M) (B : P → K.Mod ι) (u : M ≲ᵤ B := by within_all) (l : 0 ≤ Λ := by positivity) :
    w.lenHull Λ M B + (Λ' - Λ) * w.lenShare B X ≤ w.lenHull Λ' M B + w.lengthDeficit Λ' X B := by
  refine sub_le_iff_le_add.1 (w.le_lenHull fun J j v => ?_)
  have := l.trans p
  linear_combination w.lenHull_le Λ B (sup_le i j) + (Λ' - Λ) * (w.lenShare_sup B X J) + Λ * w.lenShare_sup B X J + w.mul_lenShare_quot_le Λ' X J B
    - len_eq_of_le_left i J + mul_le_mul_of_nonneg_left (w.lenShare_le_lenShare B (le_sup_left : X ≤ X ⊔ J)) (sub_nonneg.2 p)

theorem lenShare_smul (Z : K.Mod Unit) (B : P → K.Mod ι) (M) (m : Apart Z M := by sites) (b : ∀ z, Apart Z (B z) := by sites) (u : M ≲ᵤ B := by within_all) :
    w.lenShare (fun z => Z • B z) (Z • M) = frk Z * w.lenShare B M := by
  simp only [lenShare, len_smul_right Z M _ (u.within _) m (b _), const_mul]

theorem lenHull_smul (c : S.Countable) (Λ : ℝ) (Z : K.Mod Unit) (M : K.Mod ι) (B : P → K.Mod ι) (m : Lies S M := by sites) (b : ∀ z, Lies S (B z) := by sites)
    (o : Lies Sᶜ Z := by sites) (v : Z ≲ ball 0 := by within) (u : M ≲ᵤ B := by within_all) (l : 0 ≤ Λ := by positivity) :
    w.lenHull Λ (Z • M) (fun z => Z • B z) = rk (span Z) * w.lenHull Λ M B := by
  have u' := u.smul Z
  apply le_antisymm
  · have h := w.isLenMinimiser Λ M B; have j := w.lies_lenMinimiser Λ c m b
    refine (w.lenHull_le Λ _ (smul_le_right h.le) (Within.rfl.smul h.within)).trans_eq ?_
    rw [len_smul_right _ _ _ h.within, w.lenShare_smul _ _ _ (u := u.of_within h.le.within), fibreRank_eq₂ _, ← h.eq]; ring
  obtain e | n := eq_or_ne Z ⊥
  · exact (w.lenHull_nonneg _ _ u').trans' (by simp [e, rk_bot])
  refine w.le_lenHull fun J i k => ?_
  obtain ⟨U, cU, _⟩ := exists_lies J; obtain ⟨V, cV, _⟩ := exists_lies Z
  obtain ⟨e⟩ := nonempty_spectator n c (c.union (cU.union cV))
  have s (z) : len J (Z • B z) = rk (span Z) * len (e.down J) (B z) := by
    rw [← e.len_down (by sites) (by sites) (i.trans (smul_le_span_pow ..)) (i.trans_within (u'.within z)), e.cancel (b z)]
  rw [← e.len_down (by sites) (by sites) (smul_le_span_pow ..) k, e.cancel m, lenShare, funext s, const_mul, ← lenShare]
  linear_combination mul_le_mul_of_nonneg_left (w.lenHull_le Λ B (e.cancel m ▸ e.mono i) (e.cancel m ▸ e.within k)) (rk_nonneg (span Z))

theorem lengthDeficit_smul (c : S.Countable) (Λ : ℝ) (Z : K.Mod Unit) (M : K.Mod ι) (B : P → K.Mod ι) (m : Lies S M := by sites) (b : ∀ z, Lies S (B z) := by sites)
    (o : Lies Sᶜ Z := by sites) (v : Z ≲ ball 0 := by within) (u : M ≲ᵤ B := by within_all) (l : 0 ≤ Λ := by positivity) :
    w.lengthDeficit Λ (Z • M) (fun z => Z • B z) = rk (span Z) * w.lengthDeficit Λ M B := by
  rw [lengthDeficit, w.lenHull_smul c Λ Z M B, w.lenShare_smul Z B M, fibreRank_eq₂ _, lengthDeficit]; ring

variable {w} in
protected theorem IsLenMinimiser.smul (h : w.IsLenMinimiser Λ M B J) (c : S.Countable) (Z : K.Mod Unit) (m : Lies S M := by sites) (j : Lies S J := by sites)
    (b : ∀ z, Lies S (B z) := by sites) (o : Lies Sᶜ Z := by sites) (v : Z ≲ ball 0 := by within) (u : M ≲ᵤ B := by within_all) (l : 0 ≤ Λ := by positivity) :
    w.IsLenMinimiser Λ (Z • M) (fun z => Z • B z) (Z • J) := ⟨smul_le_right h.le, Within.rfl.smul h.within, by
  rw [w.lenHull_smul c Λ Z M B, len_smul_right _ _ _ h.within, w.lenShare_smul _ _ _ (u := u.of_within h.le.within), fibreRank_eq₂ _, ← h.eq]; ring⟩

theorem mul_lenHull_le_of_lenShare (c : S.Countable) (Λ : ℝ) (k : ∀ z, Z • B z ≤ C z) (h : ∀ J ≤ M, Lies S J → y * w.lenShare B J ≤ w.lenShare C (Z • J) + ε)
    (m : Lies S M := by sites) (b : ∀ z, Lies S (B z) := by sites) (o : Lies Sᶜ Z := by sites) (v : Z ≲ ball 0 := by within) (u : M ≲ᵤ B := by within_all)
    (l : 0 ≤ Λ := by positivity) (p : 0 ≤ y := by positivity) : y * w.lenHull Λ M B ≤ w.lenHull Λ (Z • M) C + Λ * ε := by
  have u' := (u.smul Z).mono k
  have := HarderNarasimhanLattice.le_of_increments (f := fun t => y * w.lenHull t M B - w.lenHull t (Z • M) C - t * ε) (m := fun t => -y * w.lenShare B (w.lenMinimiser t M B)) l ?_
  · rw [w.lenHull_of_le_one (Λ := 0) M B (by simp)] at this; linarith [w.lenHull_nonneg (Λ := 0) _ _ u']
  intro t s t0 ts _
  have s0 := t0.trans ts
  have a := w.isLenMinimiser s M B; have j := w.lies_lenMinimiser s c m b
  generalize w.lenMinimiser s M B = J at *
  have uJ := u.of_within a.le.within
  have d := w.lengthDeficit_mono (le_refl s) k (uJ.smul Z)
  rw [w.lengthDeficit_smul c s Z J B, a.lengthDeficit_self] at d
  linear_combination y * (w.isLenMinimiser t M B).tangent s + w.lenHull_add_le_of_le ts (smul_le_right (I := Z) a.le) C + d
    + mul_le_mul_of_nonneg_left (h J a.le j) (sub_nonneg.2 ts)

end Weight
end RankTwoForms
