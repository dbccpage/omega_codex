import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Contact.Modulus
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Contact.Reduction

noncomputable section

namespace FormsAsCovers.Blur.Contact

open Grand GaussianFoundations.Galois Filter Topology Far 𝔸
open GaussianFoundations hiding red
open GaussianFoundations.Laurent (lin)
open QuaternionForms (VField)

variable {k k' L : Lin} [Sited k] [Sited k'] [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] {E ι : Type} [VField E] [Finite ι] {ε : ℝ}

def Exact (y : SitedFieldEmbedding k (lin E)) : Prop := ∀ (θ) ⦃ι : Type⦄ [Finite ι] (X Y : k.Sub ι), exc (red θ (y X)) (red θ (y Y)) = exc X Y

theorem Exact.comp {y : SitedFieldEmbedding k (lin E)} (h : Exact y) (σ : SitedFieldEmbedding k' k) : Exact (y.comp σ) := fun θ _ _ X Y => (h θ (σ X) (σ Y)).trans (σ.excess_hom_eq X Y)

theorem Exact.dist_eq {y : SitedFieldEmbedding k (lin E)} (h : Exact y) (θ) (X Y : k.Sub ι) : dist (red θ (y X)) (red θ (y Y)) = dist X Y := by
  simp only [dist_eq_excess_add_excess, h θ]

structure IsContact (y x : SitedFieldEmbedding (Sht (matrices L) n) (lin E)) : Prop where
  left : Exact y
  right : Exact x
  const {ι : Type} [Finite ι] (C : (Const L).Sub ι) : y (Sht.const _ n C) = x (Sht.const _ n C)
  leg₁ {ι : Type} [Finite ι] {Z : L.Sub ι} : legField L n Z → y (Sht.leg₁ L n Z) = x (Sht.leg₁ L n Z)
  leg₂ {ι : Type} [Finite ι] {Z : L.Sub ι} : legField L n Z → y (Sht.leg₂ L n Z) = x (Sht.leg₂ L n Z)
  dist_le (θ) {ι : Type} [Finite ι] (X : (Sht (matrices L) n).Sub ι) : dist (red θ (y X)) (red θ (x X)) ≤ modulus θ X

namespace IsContact

variable {y x : SitedFieldEmbedding (Sht (matrices L) n) (lin E)} (h : IsContact y x)
include h

protected theorem symm : IsContact x y :=
  ⟨h.right, h.left, fun C => (h.const C).symm, fun z => (h.leg₁ z).symm, fun z => (h.leg₂ z).symm, fun θ _ _ X => (dist_comm ..).trans_le (h.dist_le θ X)⟩

protected theorem act {g : GL (Fin n) 𝔸} (m : g ∈ linearGL n) (d : absDet g = 1) : IsContact (y.comp (Sht.act _ g)) (x.comp (Sht.act _ g)) :=
  ⟨h.left.comp _, h.right.comp _, by simp [h.const], fun z => by simp [Sht.act_leg₁ z, h.leg₁ z],
    fun z => by simp [Sht.act_leg₂ z m, d, ← Sht.flow_leg₂ z, h.leg₂ z], fun θ _ _ X => (h.dist_le θ _).trans_eq (modulus_act X d)⟩

protected theorem mirror : IsContact (y.comp (mirror L n)) (x.comp (mirror L n)) :=
  ⟨h.left.comp _, h.right.comp _, by simp [h.const], fun z => by simp [mirror_leg₁ z, h.leg₂ z], fun z => by simp [mirror_leg₂ z, h.leg₁ z],
    fun θ _ _ X => (h.dist_le θ _).trans_eq (modulus_mirror X)⟩

end IsContact

theorem congruence (X : (Sht (matrices L) n).Sub ι) (p : 0 < ε) : ∀ᶠ θ in shallow, ∀ (E : Type) [VField E] (y x : SitedFieldEmbedding (Sht (matrices L) n) (lin E)),
    IsContact y x → ∀ g, absDet g = 1 → dist (red θ (y (Sht.act _ g X))) (red θ (x (Sht.act _ g X))) < ε :=
  (eventually_modulus_lt X p).mono fun θ l _ _ _ _ h _ d => (h.dist_le θ _).trans_lt (by rwa [modulus_act X d])

end FormsAsCovers.Blur.Contact
