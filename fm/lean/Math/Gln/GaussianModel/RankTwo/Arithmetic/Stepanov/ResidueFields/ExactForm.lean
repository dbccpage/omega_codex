import Gln.GaussianModel.MaassForms.RichFields.UltraproductRepresentatives
import Gln.GaussianModel.RankTwo.Arithmetic.Stepanov.ResidueFields.PositiveMean

namespace RankTwoForms.Arithmetic.Legs
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Maass Filter Topology

variable {Λ : Legs} {L : Lin} [World L] [Sheaves L] [Places L] {Θ : Integers.Theta L} {Q : Square Θ} [Q.Crossings] [Q.Taylor] [Q.Rationals] {P : SubField L}
  {α β γ : Type} [Finite α] [Finite β] [Finite γ]

theorem Stacks.exact (stack : Λ.Stacks Q P) (le : Θ.field ≤ P) {Y : α → ℕ → L.Sub Unit} {Z : β → ℕ → L.Sub Unit} {g : γ → Equiv.Perm Site}
    {T : α → Set Site} {S : Set Site} (count : S.Countable) (sub : ∀ a, T a ⊆ S) (o : ∀ a n, On (T a) (Y a n))
    (y : ∀ a, Λ.rational Q P (ulim Λ.𝒰 (Y a))) (z : ∀ b, Λ.IsFar (Z b)) (fix : ∀ c, ∀ s ∉ S, g c s = s) :
    ∃ V : α → (FieldUltrapower Λ.𝒰 L).Sub Unit, ∀ a, Λ.base Q P (V a) ∧ On (T a ∪ Sᶜ) (V a) ∧ rk (V a) = rk (ulim Λ.𝒰 (Y a)) ∧
      (∀ c a', perm (g c) (ulim Λ.𝒰 (Y a)) ≤ ulim Λ.𝒰 (Y a') → perm (g c) (V a) ≤ V a') ∧
      ∀ b, Λ.meanMeet Q (Y a) (Z b) ≤ rk (V a ⊓ ulim Λ.𝒰 (Z b)) := by
  obtain ⟨e, X, t, m, h⟩ := exists_base (Λ := Λ) (Q := Q) le (p := fun ε n (X : α → L.Sub Unit) => ∀ a, On (T a ∪ Sᶜ) (X a) ∧
      dist (rk (X a)) (rk (ulim Λ.𝒰 (Y a))) ≤ ε ∧ (∀ c a', perm (g c) (ulim Λ.𝒰 (Y a)) ≤ ulim Λ.𝒰 (Y a') → exc (perm (g c) (X a)) (X a') ≤ ε) ∧
      ∀ b, Λ.meanMeet Q (Y a) (Z b) - ε ≤ rk (X a ⊓ Z b n)) fun ε p => by
    obtain ⟨V, v⟩ := stack α β Y Z T S count sub o (fun a => (rational_iff le).1 (y a)) z _ (half_pos p)
    choose X _ o x using fun a => exists_ultralimit_on (v a).2.2.1
    obtain rfl := funext x
    refine ⟨X, fun a => ⟨(rational_iff le).2 (v a).1, far_iff.2 (v a).2.1⟩, eventually_all.2 fun a => ?_⟩
    obtain ⟨-, -, -, r, l, k⟩ := v a
    have half := half_lt_self p
    simp only [eventually_and, eventually_all]
    exact ⟨.of_forall (o a), ((tendsto_rk_ultralimit _ _).dist tendsto_const_nhds).eventually_le_const (r.trans_lt half),
      fun c a' i => (tendsto_exc_ultralimit _ _ _).eventually_le_const (by simpa using (l _ a' (fix c) i).trans_lt half),
      fun b => (tendsto_rk_ultralimit _ _).eventually_const_le (by rw [ultralimit_inf]; linarith [meanMeet_le (k b)])⟩
  rw [eventually_all] at h
  refine ⟨fun a => ulim Λ.𝒰 (X a), fun a => ⟨m a, on_ultralimit ((h a).mono fun _ h => h.1), ?_, fun c a' l => ?_, fun b => ?_⟩⟩
  · exact tendsto_nhds_unique (tendsto_rk_ultralimit _ _) (tendsto_iff_dist_tendsto_zero.2 (squeeze_zero' (by simp) ((h a).mono fun _ h => h.2.1) t))
  · rw [← ultralimit_perm, ultralimit_le_iff]; exact squeeze_zero' (by simp) ((h a).mono fun _ h => h.2.2.1 c a' l) t
  · simpa using le_of_tendsto_of_tendsto (t.const_sub _) (tendsto_rk_ultralimit Λ.𝒰 fun n => X a n ⊓ Z b n) ((h a).mono fun _ h => h.2.2.2 b)

end RankTwoForms.Arithmetic.Legs
