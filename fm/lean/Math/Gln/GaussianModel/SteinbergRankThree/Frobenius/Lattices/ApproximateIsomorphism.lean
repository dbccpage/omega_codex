import Gln.GaussianModel.SteinbergRankThree.Frobenius.Lattices.SmallRankInclusions

namespace SteinbergRankThree.Frobenius
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology RankTwoForms RankTwoForms.ValuedField

section
variable {L : Lin} {ι κ : Type} [Finite ι] [Finite κ] (R : L.Sub (ι ⊕ κ))

theorem relPreimage_image_sup (X : L.Sub ι) (Y) : R.relPreimage (R.relImage X ⊔ Y) ≤ X ⊔ R.relPreimage Y := fun v h => by
  obtain ⟨_, k, r⟩ := mem_relPreimage.1 h
  obtain ⟨a, m, b, n, rfl⟩ := Lin.Sub.mem_sup.1 k
  obtain ⟨u, m, s⟩ := mem_relImage.1 m
  exact Lin.Sub.mem_sup.2 ⟨u, m, v - u, mem_relPreimage.2 ⟨b, n, by simpa using r.sub s⟩, by simp⟩

theorem relImage_sup_le {X : L.Sub ι} {V} (l : X ≤ R.relPreimage V) (Y) : R.relImage (X ⊔ Y) ≤ R.relImage X ⊔ R.relImage Y := fun v h => by
  obtain ⟨_, k, r⟩ := mem_relImage.1 h
  obtain ⟨a, m, b, n, rfl⟩ := Lin.Sub.mem_sup.1 k
  obtain ⟨u, -, s⟩ := mem_relPreimage.1 (l m)
  exact Lin.Sub.mem_sup.2 ⟨u, mem_relImage.2 ⟨a, m, s⟩, v - u, mem_relImage.2 ⟨b, n, by simpa using r.sub s⟩, by simp⟩

theorem le_relPreimage_image {X : L.Sub ι} {V} (l : X ≤ R.relPreimage V) : X ≤ R.relPreimage (R.relImage X) := fun v h =>
  let ⟨u, _, s⟩ := mem_relPreimage.1 (l h); mem_relPreimage.2 ⟨u, mem_relImage.2 ⟨v, h, s⟩, s⟩

theorem relPreimage_sup_prod (E : L.Sub ι) (Y) : (R ⊔ E.prod ⊥).relPreimage Y = R.relPreimage Y ⊔ E := by
  have : E.prod ⊥ ≤ Y.comap .snd := inf_le_right.trans (by gcongr; exact bot_le)
  rw [relPreimage, ← inf_sup_assoc_of_le _ this, Lin.Sub.map_sup]; simp [relPreimage]

end

variable {Ω : Lin} [Tensor Ω] [ValuedField Ω] {Λ Λ' Λ₀ Λ₁ E Γ Y Z : Ω.Mod Unit} {A A' : Ω.Sub Unit} {S : Ω.Sub (Unit ⊕ Unit)} {b s e : ℝ}

theorem gens_cut_le (l : Λ' ≤ Λ) (w : Λ ≲ ball 0) : gens Λ' (Λ₀ ⊓ (Λ' ⊔ E) ⊔ E) ≤ gens Λ (Λ₀ ⊔ E) := by
  rw [inf_comm, inf_sup_assoc_of_le _ le_sup_right]
  exact (gens_anti _ (inf_le_inf_right _ le_sup_left)).trans (by rw [gens_inf]; exact gens_mono l le_rfl)

theorem lack_le_of_deep (w : Λ ≲ ball 0) (p : 0 < s) : lack Λ (Y ⊔ Z) ≤ gens Λ (Y ⊔ E ⊔ Z) + lack E (twist s Λ ⊔ Z) := by
  grw [lack_eq_gens Λ, ← gens_sup_twist _ _ p, gens_le_lack le_rfl, lack_triangle _ (Y ⊔ E ⊔ Z), lack_eq_gens Λ, sup_right_comm Y E, sup_comm _ E,
    lack_sup_of_le le_sup_left]
  gcongr _ + lack _ ?_; order

theorem tendsto_gens_twist (w : Λ ≲ ball 0) (Z) : Tendsto (fun t => gens (twist t Λ) Z) atTop (𝓝 (exc (span Λ) (span Z))) := by
  convert (tendsto_rkLead_atTop Λ Z).const_sub (freeRk Λ) using 2
  · simp [rkLead]
  · have := rk_sup_add_inf (span Λ) (span Z)
    simp only [freeRk, core_eq_bot w, exc, sup_bot_eq, inf_comm (span Z)]; linarith

theorem len_le_of_lack (p : 0 ≤ b) (l : twist b Λ ≤ Y) (l' : twist b Γ ≤ Z) (w : Γ ≲ ball 0) (h : ∀ t, lack (twist t Λ) Y ≤ lack (twist t Γ) Z + e) :
    len Λ Y ≤ len Γ Z + b * e := by
  have i (X Y : Ω.Mod Unit) := (antitone_gens X Y).intervalIntegrable (μ := MeasureTheory.volume) (a := 0) (b := b)
  have := intervalIntegral.integral_mono p (i Λ Y) ((i Γ Z).add (intervalIntegrable_const (c := e))) fun t => by
    dsimp; grw [gens_le_lack le_rfl, h, lack_eq_gens (twist t Γ) Z]
  rw [intervalIntegral.integral_add (i ..) intervalIntegrable_const] at this
  simpa [len_eq_integral_gens p l, len_eq_integral_gens p l'] using this

structure Pushes (S : Ω.Sub (Unit ⊕ Unit)) (A A' : Ω.Sub Unit) (Λ Λ' Λ₀ Λ₁ Γ : Ω.Mod Unit) (b e : ℝ) : Prop where
  le : Λ₀ ≤ Λ
  upper : Λ₁ ≤ Λ₀
  lower : twist b Λ₀ ≤ Λ₁
  source : Λ₀ ≤ (sub S).relPreimage Γ
  first : lack Λ (Λ₀ ⊔ sub A) ≤ e
  second : lack Λ' (Λ₁ ⊔ sub A) ≤ e
  back : lack Λ₁ (Λ' ⊔ sub A) ≤ e
  onto : lack Γ ((sub S).relImage Λ₀ ⊔ sub A') ≤ e
  preimage : exc (S.relPreimage A') A ≤ e
  image : exc (S.relImage A) A' ≤ e

namespace Pushes
variable (h : Pushes S A A' Λ Λ' Λ₀ Λ₁ Γ b e)
include h

local notation "Γ'" => Lin.Sub.relImage (sub S) Λ₁ ⊔ twist b Γ

theorem onto_twist (t) : lack (twist t Γ) ((sub S).relImage (twist t Λ₀) ⊔ sub A') ≤ e := by simpa using (lack_twist t ..).trans_le h.onto

theorem pull : lack ((sub S).relPreimage (Γ' ⊔ sub A')) (Λ' ⊔ sub A) ≤ 3 * e := by
  have a : lack (Γ' ⊔ sub A') ((sub S).relImage Λ₁ ⊔ sub A') ≤ e := by
    grw [sup_right_comm, sup_comm, lack_sup, ← h.lower, h.onto_twist]
  have c : lack ((sub S).relPreimage (sub A')) (Λ' ⊔ sub A) ≤ e := by grw [← le_sup_right, ← Hom.map_relPreimage, lack_sub, h.preimage]
  grw [lack_triangle _ ((sub S).relPreimage ((sub S).relImage Λ₁ ⊔ sub A')), lack_relPreimage_le, a, relPreimage_image_sup, lack_sup_le, h.back, c]
  linarith

theorem lack_le (t) : lack (twist t Λ) (Λ' ⊔ sub A) ≤ lack (twist t Γ) (Γ' ⊔ sub A') + 4 * e := by
  have a : lack (twist t Λ) (twist t Λ₀ ⊔ sub A) ≤ e := by simpa using (lack_twist t ..).trans_le h.first
  have c : twist t Λ₀ ≤ (sub S).relPreimage (twist t Γ) := by grw [h.source]; simp
  grw [lack_triangle _ (twist t Λ₀ ⊔ sub A), a, lack_sup_of_le le_sup_right, c, lack_triangle _ ((sub S).relPreimage (Γ' ⊔ sub A')), h.pull,
    lack_relPreimage_le]
  linarith

theorem le_lack (t) : lack (twist t Γ) (Γ' ⊔ sub A') ≤ lack (twist t Λ) (Λ' ⊔ sub A) + 4 * e := by
  have a : lack ((sub S).relImage (Λ₁ ⊔ sub A)) (Γ' ⊔ sub A') ≤ e := by
    grw [relImage_sup_le _ (h.upper.trans h.source), sup_comm, lack_sup_of_le (by order), ← Hom.map_relImage, ← le_sup_right, lack_sub, h.image]
  have c : lack (twist t Λ₀) (Λ₁ ⊔ sub A) ≤ lack (twist t Λ) (Λ' ⊔ sub A) + e := by grw [h.le, lack_triangle _ (Λ' ⊔ sub A), lack_sup_of_le le_sup_right, h.second]
  grw [lack_triangle _ ((sub S).relImage (twist t Λ₀) ⊔ sub A'), h.onto_twist, lack_sup_of_le le_sup_right,
    lack_triangle _ ((sub S).relImage (Λ₁ ⊔ sub A)), a, lack_relImage_le, c]
  linarith [(lack_nonneg ..).trans h.first]

theorem len_near (p : 0 ≤ b) (l : twist b Λ ≤ Λ') (w : Λ ≲ ball 0) (w' : Γ ≲ ball 0) : |len Γ (Γ' ⊔ sub A') - len Λ (Λ' ⊔ sub A)| ≤ b * (4 * e) :=
  abs_sub_le_iff.2 ⟨sub_le_iff_le_add'.2 (len_le_of_lack p (by order) (by order) w h.le_lack),
    sub_le_iff_le_add'.2 (len_le_of_lack p (by order) (by order) w' h.lack_le)⟩

end Pushes
end SteinbergRankThree.Frobenius
