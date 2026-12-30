import Gln.GaussianModel.RankTwo.Heights.TaylorLayers.GroundFieldReduction
import Gln.GaussianModel.RankTwo.Descent.Defs

noncomputable section
namespace RankTwoForms.Heights.Thick
open GaussianFoundations hiding red
open GaussianFoundations.Galois GaussianFoundations.Integers Maass Planes Points Filter ValuedField Descent
variable {τ : Scale} {L Ω E : Lin} [World L] [Sheaves L] [Places L] [HasCopies L] {W : AllFields τ L} {Θ : Integers.Theta L} {Q : Square Θ} [Q.Crossings] [Imitations Q]
  [Tensor Ω] [Complete Ω] [Tensor E] [Complete E] [IsRich E] {S : GenericSurface Ω} {C : Coordinate W} {R : S.Realises C} {j : SitedFieldEmbedding S.const.lin E}
  {I : Type} {𝒢 : Ground Q R j} {F : Far W} (𝓠 : 𝒢.AtPrime F) {𝒰 : Ultrafilter I} [Unbounded (𝒰 : Filter I)] {δ B : I → ℝ} {pad : Set Site} {ρ : ℝ}
  (V : ValuedProd 𝒰 (fun _ => F.K) δ) (pos : ∀ᶠ i in 𝒰, 0 < δ i) (small : ∀ᶠ i in 𝒰, δ i ≤ 1) {Ψ : I → ℕ → F.K.Sub (Unit ⊕ Unit)} [∀ n, HasLim (Ψ · n)]
include small

theorem nonempty_imitation {A : Coeff S} {f : SitedFieldEmbedding S.const.lin V.K.Res} (incl : SitedFieldEmbedding A.k (FieldUltrapower 𝒰 L)) (e : A.Hom ⟨V.K.Res, f⟩)
    (eq : e.emb = (far (isTrivial_near 𝓠) V pos).comp incl) (low : ∀ Z : I → L.Sub (Unit ⊕ Unit), IsLow 𝒰 B Θ.field Z → ∃ X, incl X = ulim 𝒰 Z)
    (Y : Presented V.K.Res S) (source : Y.source = ⊤) (rel : ∀ n, Y.rel n = (red (V.lim (Ψ · n))).relImage ⊥) (cp : pad.Countable) (d : Disjoint pad Y.sites)
    (on : ∀ n, On (pad ∪ Y.sites) (Y.rel n)) (flat : IsFlat 𝒰 δ Ψ) (cheap : ∀ m, ∀ ε > 0, ∀ η > 0, ∀ᶠ i in 𝒰, IsPresentedOnInterval 𝓠 pad ρ m (δ i) ε (η * B i) (Ψ i)) :
    Nonempty (Y.Imitation (K := ⟨V.K.Res, f⟩) e) := by
  obtain ⟨U, cU, dU, sub, o⟩ : ∃ U : Set Site, U.Countable ∧ Disjoint pad U ∧ Y.sites ⊆ U ∧ ∀ i n, On (pad ∪ U) (Ψ i n) := by
    choose U c o using fun n => HasLim.exists_on (Ψ · n)
    exact ⟨(Y.sites ∪ ⋃ n, U n) \ pad, (Y.countable.union (Set.countable_iUnion c)).mono Set.sdiff_subset, Set.disjoint_sdiff_right,
      Set.subset_sdiff.2 ⟨Set.subset_union_left, d.symm⟩, fun i n => by rw [Set.union_sdiff_self]; exact On.inr (On.inr (On.mono (o n i) (Set.subset_iUnion U n)))⟩
  obtain ⟨c, copies, -⟩ := exists_copies ℕ cp cU cp dU
  have has (n) : HasLim fun i => copiesOf c (Ψ i) n := HasLim.perm (X := (Ψ · _)) _
  obtain ⟨X, T, cT, dT, subset, x, cover⟩ := exists_covers (Ψ := fun i => copiesOf c (Ψ i)) (B := B) (P := Θ.field) (isTrivial_near 𝓠) V pos cp
    (fun n => by simpa only [copiesOf, dimAt_perm] using flat _) (fun Δ q m ε p => by
    have k : 0 < 3 + 4 * m / Δ := by have := q.1; positivity
    obtain ⟨C, r, h⟩ := exists_hasImitation 𝓠 ρ m (div_pos p k)
    filter_upwards [cheap m _ (div_pos p k) _ (div_pos p r), pos, small] with i cheap a b
    simpa only [← mul_assoc C, mul_div_cancel₀ ε k.ne', mul_div_cancel₀ ε r.ne'] using h pad U c _ Δ _ _ cp cU copies (o i) ⟨a, b⟩ q cheap)
    (Set.countable_iUnion fun i => cU.image (c i)) (Set.disjoint_iUnion_right.2 copies.shared)
  choose Z z using fun j n => low _ (x j n)
  have e₁ (j n) : e.emb ((Z j n).relImage ⊥) = (far (isTrivial_near 𝓠) V pos (ulim 𝒰 (X j · n))).relImage ⊥ := by simp [eq, z]
  have e₂ (p : ℕ × ℕ) : perm (c p.1) (Y.rel p.2) = (red (V.lim fun i => copiesOf c (Ψ i) (p.1.pair p.2))).relImage ⊥ := by simp [copiesOf, rel]
  refine ⟨source, pad, T, ⟨cp, cT⟩, dT, on, c, copies.mono le_rfl sub, fun i => (Set.image_mono sub).trans (Set.iUnion_subset_iff.1 subset i),
    fun j p => (Z j (p.1.pair p.2)).relImage ⊥, ?_⟩
  simp only [e₁, e₂]
  exact ⟨fun j _ => cover.rk_eq j _, fun j _ _ n => cover.le j fun a => (n a).1.pair (n a).2,
    fun n _ _ g o m => cover.tendsto (fun a => (n a).1.pair (n a).2) g o <| by
    obtain ⟨C, rfl⟩ := (SitedFieldEmbedding.range_apply _).1 m
    exact (SitedFieldEmbedding.range_apply _).2 ⟨incl (A.f C), congrArg (fun σ : SitedFieldEmbedding _ _ => σ C) (eq ▸ e.comm)⟩⟩

end RankTwoForms.Heights.Thick
