import Gln.GaussianModel.Ramanujan.Sheaf.Colouring
import Gln.GaussianModel.Ramanujan.LengthCategory.ColouredSpaces

namespace RamanujanBound
open CategoryTheory Limits Variety Filter

section
variable {C : Type*} [Category C] [Abelian C] [SemiLength C] {ι : Type} [Fintype ι] {A : C} {B : ι → C} {e : A ⟶ A} {e' : ∀ i, B i ⟶ B i}

attribute [local instance] Abelian.hasFiniteBiproducts

theorem rank_le_sum_of_mono (f : ∀ i, A ⟶ B i) (m : ∀ {W} (g : W ⟶ A), (∀ i, g ≫ f i = 0) → g = 0) (c : ∀ i, e ≫ f i = f i ≫ e' i) :
    rank e ≤ ∑ i, rank (e' i) := by
  have : Mono (biproduct.lift f) := Preadditive.mono_of_cancel_zero _ fun g z => m g fun i => by simpa using z =≫ biproduct.π B i
  rw [← rank_biproduct_map, ← rank_comp_mono e (biproduct.lift f), show e ≫ _ = biproduct.lift f ≫ biproduct.map e' by ext; simp [c]]
  exact rank_comp_le_right ..

theorem rank_le_sum_of_epi (f : ∀ i, B i ⟶ A) (m : ∀ {W} (g : A ⟶ W), (∀ i, f i ≫ g = 0) → g = 0) (c : ∀ i, f i ≫ e = e' i ≫ f i) :
    rank e ≤ ∑ i, rank (e' i) := by
  have : Epi (biproduct.desc f) := Preadditive.epi_of_cancel_zero _ fun g z => m g fun i => by simpa using biproduct.ι B i ≫= z
  rw [← rank_biproduct_map, ← rank_epi_comp (biproduct.desc f) e, show _ ≫ e = biproduct.map e' ≫ biproduct.desc f by ext; simp [c]]
  exact rank_comp_le_left ..
end

variable {k : Type} [CommRing k] {X : Variety k} {C : Type} [SmallCategory C] [Abelian C] [SemiLength C] {E : X.Sheaf C} {Z : Set X.Point}
  {σ : Type} [Fintype σ] {a b g h : X.G} {Ω : Type} [MeasurableSpace Ω] {𝒞 : Colours Ω}

namespace GrMod
variable [X.Projective]

theorem rank_app_le (s : X.SaturatedOn Z E.el) (S : X.System σ) (d : S.deg + a = b) (e : E ⟶ E) :
    rank (e.app a) ≤ Fintype.card σ * rank (e.app b) :=
  (rank_le_sum_of_mono (fun i => E.act a b (S.val i)) (fun g z => obj_ext fun m => s.cancel (S.avoids Z) fun i => by
    simpa [E.smul_of _ (S.mem i) d] using congr((FreydMitchellEmbedding C).map $(z i) m)) fun _ => (e.comm ..).symm).trans (by simp)

theorem bounded_of_ray (s : X.SaturatedOn Z E.el) (hh : X.Ample h) {e : 𝒞 → (E ⟶ E)}
    (b : ∃ᶠ n : ℕ in atTop, ∃ c, ∀ B, rank ((e B).app (g + n • h)) ≤ c * 𝒞.mass B) (a : X.G) : ∃ c, ∀ B, rank ((e B).app a) ≤ c * 𝒞.mass B := by
  obtain ⟨n, ⟨c, b⟩, gen⟩ := (b.and_eventually (hh.eventually_generated (g - a))).exists
  obtain ⟨m, S, d⟩ := gen.system
  exact ⟨m * c, fun B => by grw [rank_app_le (b := g + n • h) s S (by rw [d]; abel), b, Fintype.card_fin, mul_assoc]⟩

theorem Colouring.density_le {Γ : Type} [Group Γ] [MulAction Γ Ω] {π : X.Covering Γ} [𝒞.Invariant Γ] (c : E.Colouring π 𝒞)
    (V : π.Compact) (S : X.System σ) (d : S.deg + a = b) : (c.space V a).density ≤ Fintype.card σ * (c.space V b).density :=
  have := c.regular
  Coloured.density_le fun B => (rank_app_le (saturated _ _) S d (c.e V B)).trans (by rw [mul_assoc]; gcongr; exact (c.space V b).rank_le B)

end GrMod
end RamanujanBound
