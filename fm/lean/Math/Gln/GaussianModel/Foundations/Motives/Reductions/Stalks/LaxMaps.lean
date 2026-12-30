import Gln.GaussianModel.Foundations.Sheaves.Reduction.Main
import Gln.GaussianModel.Foundations.Ultralimits.Sites

noncomputable section
namespace GaussianFoundations.Motives.Local.Build
open Lin.Sub Sheaf Filter Topology
variable {Λ K K' : Lin} [Ranked K] [Ranked K'] {ι κ : Type} [Finite ι] [Finite κ]

structure IsCut (A : Λ.Sub Unit) (φ : Lax Λ K) : Prop where
  surjective : φ.Surjective
  inf_top {ι : Type} [Finite ι] (F : Λ.Sub ι) : φ (F ⊓ A.pow ι) = φ F
  map {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) {F : Λ.Sub ι} : F ≤ A.pow ι → φ (F.map f) = (φ F).map f

namespace IsCut
variable {A : Λ.Sub Unit} {φ : Lax Λ K} (c : IsCut A φ)
include c

omit [Ranked K] in
theorem exists_le (Z : K.Sub ι) : ∃ F ≤ A.pow ι, φ F = Z := let ⟨F, e⟩ := c.surjective Z; ⟨_, inf_le_right, (c.inf_top F).trans e⟩

omit [Ranked K] in
theorem sup {F G : Λ.Sub ι} (h : F ≤ A.pow ι) (k : G ≤ A.pow ι) : φ (F ⊔ G) = φ F ⊔ φ G := by
  rw [Lin.Sub.sup_eq_map, c.map, Lax.map_prod, ← Lin.Sub.sup_eq_map]
  exact fun x m => mem_pow.2 (Sum.rec (mem_pow.1 (h (mem_prod.1 m).1)) (mem_pow.1 (k (mem_prod.1 m).2)))

omit [Ranked K] in
theorem exists_lax (ψ : Lax Λ K') (h : ∀ {ι : Type} [Finite ι] {F G : Λ.Sub ι}, φ F = φ G → rk (ψ F) = rk (ψ G)) :
    ∃ χ : Lax K K', ∀ {ι : Type} [Finite ι] (F : Λ.Sub ι), χ (φ F) = ψ F := by
  have mono {ι : Type} [Finite ι] {F G : Λ.Sub ι} (l : φ F ≤ φ G) : ψ F ≤ ψ G := calc
    _ = ψ (F ⊓ A.pow ι) := (eq_of_le_of_rk_le (ψ.mono inf_le_left) (h (c.inf_top F)).ge).symm
    _ ≤ ψ (F ⊓ A.pow ι ⊔ G ⊓ A.pow ι) := ψ.mono le_sup_left
    _ = ψ (G ⊓ A.pow ι) := (eq_of_le_of_rk_le (ψ.mono le_sup_right) (h (by simpa [c.sup, c.inf_top])).le).symm
    _ ≤ _ := ψ.mono inf_le_left
  obtain ⟨χ, e⟩ : ∃ χ : ∀ {ι : Type} [Finite ι], K.Sub ι → K'.Sub ι, ∀ {ι : Type} [Finite ι] (F : Λ.Sub ι), χ (φ F) = ψ F :=
    ⟨fun Z => ψ (c.surjective Z).choose, fun F => have e := (c.surjective (φ F)).choose_spec; (mono e.le).antisymm (mono e.ge)⟩
  refine ⟨⟨χ, @fun ι _ => by simpa using e (ι := ι) ⊤, @fun ι _ => by simpa using e (ι := ι) ⊥, @fun ι κ _ _ f X Y l => ?_⟩, e⟩
  obtain ⟨F, t, rfl⟩ := c.exists_le X; obtain ⟨G, rfl⟩ := c.surjective Y
  rw [e, e, ← map_le_iff]; exact (ψ.map_le F f).trans (mono (by rwa [c.map f t, map_le_iff]))

end IsCut

def toEmb (φ : Spec K K') (h : ∀ {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) (X : K.Sub ι), φ (X.map f) = (φ X).map f) : Emb K K' where
  toLax := φ.toLax
  map_map := h
  rk_eq := φ.rk_eq
  map_comap f X := eq_of_le_of_rk_le (φ.comap_le X f) <| by
    have : map f ⊤ ⊔ φ X = φ (map f ⊤ ⊔ X) := by simp [Lin.Sub.sup_eq_map, h]
    rw [φ.rk_eq, rk_comap, rk_comap, exc, this, φ.rk_eq, φ.rk_eq, exc]

theorem exists_lax_lim {U U' : Lin} [Ranked U] [Ranked U'] {𝒰 : Ultrafilter ℕ} (Γ : Ultra 𝒰 (fun _ => K) U) (Γ' : Ultra 𝒰 (fun _ => K') U')
    (φ : Lax K K') (C : ℝ) (h : ∀ {ι : Type} [Finite ι] (X Y : K.Sub ι), exc (φ X) (φ Y) ≤ C * exc X Y) :
    ∃ χ : Lax U U', ∀ {ι : Type} [Finite ι] (X : ℕ → K.Sub ι), χ (Γ.lim X) = Γ'.lim fun n => φ (X n) := by
  have mono {ι : Type} [Finite ι] {X Y : ℕ → K.Sub ι} (l : Γ.lim X ≤ Γ.lim Y) : Γ'.lim (fun n => φ (X n)) ≤ Γ'.lim fun n => φ (Y n) :=
    (Ultra.lim_le_iff Γ').2 <| squeeze_zero (by simp) (fun _ => h ..) (by simpa using ((Ultra.lim_le_iff Γ).1 l).const_mul C)
  obtain ⟨χ, e⟩ : ∃ χ : ∀ {ι : Type} [Finite ι], U.Sub ι → U'.Sub ι, ∀ {ι : Type} [Finite ι] (X : ℕ → K.Sub ι), χ (Γ.lim X) = Γ'.lim fun n => φ (X n) :=
    ⟨fun Z => Γ'.lim fun n => φ ((Ultra.surjective Γ Z).choose n), fun X =>
      have e := (Ultra.surjective Γ (Γ.lim X)).choose_spec; (mono e.le).antisymm (mono e.ge)⟩
  refine ⟨⟨χ, @fun ι _ => by simpa using e (ι := ι) fun _ => ⊤, @fun ι _ => by simpa using e (ι := ι) fun _ => ⊥, @fun ι κ _ _ f X Y l => ?_⟩, e⟩
  obtain ⟨X, rfl⟩ := Ultra.surjective Γ X; obtain ⟨Y, rfl⟩ := Ultra.surjective Γ Y
  rw [e, e, ← Γ'.lim_comap f trivial]; rw [← Γ.lim_comap f trivial] at l
  exact (mono l).trans (Ultra.lim_mono Γ' (.of_forall fun _ => φ.comap_le ..))

theorem exists_spec {L : Lin} [World L] [Sheaves L] [Complete K] (ψ : Lax (Core.lin L) K)
    (r : ∀ {ι : Type} [Finite ι] {X : L.Sub ι}, Bdl X → rk (ψ (sheaf X)) = rk X) :
    ∃ φ : Spec L K, ∀ {ι : Type} [Finite ι] {X : L.Sub ι}, Bdl X → φ X = ψ (sheaf X) := by
  have H (ι : Type) [Finite ι] : ∃ g : L.Sub ι → K.Sub ι, Continuous g ∧ ∀ X, Bdl X → g X = ψ (sheaf X) := by
    have e {X Y : L.Sub ι} (h : Bdl X) (h' : Bdl Y) : exc (ψ (sheaf X)) (ψ (sheaf Y)) ≤ exc X Y := by
      rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, r h, ← r (Bdl.inf h h'), sheaf_inf h h']; gcongr; exact ψ.inf_le ..
    have u := (LipschitzWith.mk_one (f := fun X : {X : L.Sub ι | Bdl X} => ψ (sheaf X.1))
      fun X Y => add_le_add (e X.2 Y.2) (e Y.2 X.2)).uniformContinuous
    exact ⟨_, (Degrees.dense.uniformContinuous_extend u).continuous, fun X h => Degrees.dense.extend_of_ind u ⟨X, h⟩⟩
  choose g c e using H
  refine ⟨⟨⟨g _, by simp [e], by simp [e], @fun ι κ _ _ f X Y l => ?_⟩, @fun ι _ => ?_⟩, e _ _⟩
  · suffices ∀ X Y, (g ι X).map f ≤ g κ (X.map f ⊔ Y) from map_le_iff.1 (by simpa only [sup_eq_right.2 (map_le_iff.2 l)] using this X Y)
    have := c ι; have := c κ
    refine fun X => isBundle_induction (isClosed_le (by fun_prop) (by fun_prop)) fun Y hY => ?_
    revert X
    refine isBundle_induction (isClosed_le (by fun_prop) (by fun_prop)) fun X hX => ?_
    rw [e _ _ hX, e _ _ (by in_class)]
    exact (ψ.map_le ..).trans (ψ.mono (le_sheaf (by in_class) (by simp [hX])))
  · exact eq_of_eq_on_bundle₂ (fun X h => by simp only [e _ _ h, r h]) (continuous_rk.comp (c ι))

end GaussianFoundations.Motives.Local.Build
