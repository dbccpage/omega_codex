import Gln.GaussianModel.SteinbergRankThree.ConstantExtension.Points.LimitAtInfinity
import Gln.GaussianModel.SteinbergRankThree.Line.SmallSubfields.Defs

noncomputable section
namespace SteinbergForms.GroundFieldExtension
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Maass SteinbergRankThree SteinbergRankThree.Constants Lin.Sub

variable {L k K Ω : Lin} [World L] [Tensor k] [Complete k] [Tensor K] [Tensor Ω] {Θ : Integers.Theta L} {Z : GaussianFoundations.Flow} {N : Cover Θ Z}
  (𝓔 : Enlargement N k K) {ι κ : Type} [Finite ι] [Finite κ] {ε : ℝ}

theorem exists_emb_of_point [Complete Ω] (ξ : Maass.PPoint N.field Ω) (j : SitedFieldEmbedding k Ω)
    (h : ∀ ⦃ι : Type⦄ [Finite ι] ⦃A : L.Sub ι⦄, N.field A → ∀ X, exc (ξ A) (j X) = exc (𝓔.old A) (𝓔.const X)) :
    ∃ i : SitedFieldEmbedding K Ω, i.comp 𝓔.const = j ∧ ∀ (ι : Type) [Finite ι] (A : L.Sub ι), N.field A → i (𝓔.old A) = ξ A := by
  replace h ⦃ι : Type⦄ [Finite ι] ⦃A : L.Sub ι⦄ (a : N.field A) (X) : rk (ξ A ⊓ j X) = rk (𝓔.old A ⊓ 𝓔.const X) := by
    simpa only [excess_eq_rank_sub_rank_inf₂, ξ.rk_eq a, 𝓔.old.rk_eq a, sub_right_inj] using h a X
  have ranks {ι κ : Type} [Finite ι] [Finite κ] (f : GaussianFoundations.Mat ι κ) {A} (a : N.field A) : rk (A.map f) ≤ rk ((ξ A).map f) := by
    have := h a (.ker f)
    simp only [Lin.Sub.ker, Hom.map_comap, Lax.map_bot] at this
    rw [← 𝓔.old.rk_eq (N.field.map a), 𝓔.old.map_map f a]
    linarith [rk_exact f (ξ A), rk_exact f (𝓔.old A), ξ.rk_eq a, 𝓔.old.rk_eq a]
  exact 𝓔.exists_emb (ξ := ξ.toPartialFieldEmb fun _ _ X Y x y => by simpa [x, y, ← Lin.Sub.sup_eq_map] using ranks (.fst + .snd) (Class.prod _ x y)) h

theorem exists_normal_sup {c F : SubField K} {Y : K.Sub ι} (y : (c ⊔ F) Y) (e : 0 < ε) :
    ∃ (α : Type) (_ : Finite α) (g : GaussianFoundations.Mat α ι) (A C : _), F A ∧ c C ∧ dist Y ((A ⊓ C).map g) < ε := by
  let G := Σ' (ι : Type) (_ : Finite ι), {A : K.Sub ι // F A}
  have (g : G) : Finite g.1 := g.2.1
  have l : c ⊔ F ≤ c.adjoin fun g : G => g.2.2.1 :=
    sup_le (SubField.le_adjoin _ _) fun ι f A a => SubField.adjoin_self _ (fun g : G => g.2.2.1) ⟨ι, f, A, a⟩
  obtain ⟨α, _, p, g, R, r, d⟩ := SubField.exists_expr (l y) e
  exact ⟨_, inferInstance, .snd, _, R, F.comap (f := .fst) (Class.sigma F.toClass fun a => F.perm_mem (p a) (g a).2.2.2), r, d⟩

theorem exists_normal (Y : K.Sub ι) (e : 0 < ε) :
    ∃ (α : Type) (_ : Finite α) (g : GaussianFoundations.Mat α ι) (A C : _), N.field A ∧ dist Y ((𝓔.old A ⊓ 𝓔.const C).map g) < ε := by
  obtain ⟨α, _, g, A, C, a, c, d⟩ := exists_normal_sup (𝓔.generate.ge (X := Y) trivial) e
  obtain ⟨C, rfl⟩ := 𝓔.const.range_apply.1 c
  obtain ⟨A, m, rfl⟩ := 𝓔.old.range_apply.1 a
  exact ⟨α, ‹_›, g, A, C, m, d⟩

theorem exists_pair (f : GaussianFoundations.Mat ι κ) (Y : K.Sub ι) (e : 0 < ε) : ∃ (α : Type) (_ : Finite α) (A : L.Sub α) (C : _), N.field A ∧
    ∀ {Ω : Lin} [Tensor Ω] (x : Point K Ω) (j : SitedFieldEmbedding k Ω), (∀ X : k.Sub α, x (𝓔.const X) = j X) →
      exc (𝓔.old A) (𝓔.const C) - ε ≤ exc (x (𝓔.old A)) (j C) → rk (Y.map f) ≤ rk ((x Y).map f) + 3 * ε := by
  obtain ⟨α, _, g, A, C, a, d⟩ := exists_normal 𝓔 Y e
  refine ⟨α, ‹_›, A, C ⊓ .ker (f.comp g), a, fun x j c h => ?_⟩
  simp only [excess_eq_rank_sub_rank_inf₂, x.rk_eq, Hom.map_inf, Lin.Sub.ker, Hom.map_comap, Lax.map_bot, ← inf_assoc] at h
  have l := rk_mono (inf_le_inf_right (.ker (f.comp g)) (c C ▸ x.inf_le (𝓔.old A) (𝓔.const C)))
  generalize 𝓔.old A ⊓ 𝓔.const C = B at *
  have u := abs_le.1 ((abs_rk_sub_le (Y.map f) ((B.map g).map f)).trans (dist_map_le ..))
  have v := abs_le.1 ((abs_rk_sub_le ((x Y).map f) ((x (B.map g)).map f)).trans ((dist_map_le ..).trans (x.dist_le ..)))
  have w := rk_mono (map_mono f (x.map_le B g))
  rw [Lin.Sub.map_map] at u w
  linarith [rk_exact (f.comp g) B, rk_exact (f.comp g) (x B), x.rk_eq B]

end SteinbergForms.GroundFieldExtension
