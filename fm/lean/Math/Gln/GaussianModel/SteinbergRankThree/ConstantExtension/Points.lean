import Gln.GaussianModel.SteinbergRankThree.ConstantExtension.Points.RationalPoints

namespace SteinbergRankThree.Constants
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Maass Filter Topology
open Maass.Legs (Restricts)

variable {L k k' K K' : Lin} [World L] [Integers.Large L] [Tensor k] [Complete k] [IsRich k] [Tensor k'] [Complete k'] [IsRich k']
  [Tensor K] [Complete K] [Tensor K'] [Complete K'] {Θ : Integers.Theta L} {Z Z' : Flow} {N : Cover Θ Z} {N' : Cover Θ Z'} {ι I : Type} [Finite ι]

theorem exists_enlargement (N : Cover Θ Z) (e : PartialFieldEmb (constants L) k) :
    ∃ (K : Lin) (_ : Tensor K) (_ : Complete K) (𝓔 : Enlargement N k K), 𝓔.base = e := by
  obtain ⟨I, 𝒰, _, ξ, base⟩ := Points.exists_point N e
  exact ⟨_, _, inferInstance, (Points.stationary_limit (j := udiag 𝒰 k) (ξ := ξ) (Ultrafilter.of_le (cocompact Z)) (z := id)).exists_enlargement
    fun _ _ _ n => by simp [Points.limit, N.act.const _ n, base n]⟩

namespace Enlargement
variable (𝓔 : Enlargement N k K)

theorem swaps : 𝓔.const.range.Swaps ⊤ := 𝓔.const.rich_range.swaps_iff_le_exchangeable.2 <|
  𝓔.generate ▸ sup_le le_baseConstantPart (𝓔.old.range_le.2 fun _ _ _ => 𝓔.definedOver_const_range_of_isRich)

include 𝓔 in
theorem isRich_holds : IsRich K := ⟨𝓔.const.rich_range.packings.mono le_top, 𝓔.swaps.mono le_top le_rfl⟩

theorem exists_hom (𝓔' : Enlargement N' k' K') {f} (r : Restricts N' N f) (j : SitedFieldEmbedding k k')
    (h : ∀ (ι : Type) [Finite ι] (X : L.Sub ι), Neutral X → j (𝓔.base X) = 𝓔'.base X) :
    ∃ i : SitedFieldEmbedding K K', i.comp 𝓔.const = 𝓔'.const.comp j ∧ (∀ z, (𝓔'.act z).comp i = i.comp (𝓔.act (f z))) ∧
      ∀ (ι : Type) [Finite ι] (X : L.Sub ι), N.field X → i (𝓔.old X) = 𝓔'.old X := by
  obtain ⟨i, const, old⟩ := 𝓔.exists_emb (ξ := 𝓔'.old.restrict r.le) (j := 𝓔'.const.comp j) fun _ _ A a X =>
    tendsto_nhds_unique (tendsto_const_nhds.congr <| r.surjective.forall.2 fun z => by simp [r.act_eq z a, 𝓔'.rk_act_inf z (r.le a)])
      (𝓔.tendsto_test (ξ := 𝓔'.old.restrict r.le) (j := 𝓔'.const.comp j) (fun _ _ _ n => by simp [h _ _ n, 𝓔'.eq_const_base n]) a X)
  have c {ι : Type} [Finite ι] (X : k.Sub ι) : i (𝓔.const X) = 𝓔'.const (j X) := congrArg (fun f : SitedFieldEmbedding k K' => f X) const
  refine ⟨i, const, fun z => SitedFieldEmbedding.ext fun _ _ X => 𝓔.generate.ge.trans (sup_le (c := .equalizer ((𝓔'.act z).comp i) (i.comp (𝓔.act (f z))))
    (𝓔.const.range_le.2 fun _ _ X => ?_) (𝓔.old.range_le.2 fun _ _ A a => ?_)) trivial, old⟩
  · simp [c]
  · change 𝓔'.act z (i _) = i (𝓔.act _ _)
    rw [𝓔.act_original _ a, old _ _ a, old _ _ (N.act.mem _ a), r.act_eq z a]; exact 𝓔'.act_original z (r.le a)

variable {𝓔} {ξ : PartialFieldEmb N.field k}

theorem Over.tendsto (h : 𝓔.Over ξ) {A : L.Sub ι} (a : N.field A) (X : k.Sub ι) :
    Tendsto (fun z => rk (ξ (N.act z A) ⊓ X)) (cocompact Z) (𝓝 (rk (𝓔.old A ⊓ 𝓔.const X))) := 𝓔.tendsto_test (j := .id k) h a X

theorem Over.exists_values (h : 𝓔.Over ξ) {𝒰 : Ultrafilter I} {z : I → Z} (far : Tendsto z 𝒰 (cocompact Z)) :
    ∃ i : SitedFieldEmbedding K (FieldUltrapower 𝒰 k), i.comp 𝓔.const = udiag 𝒰 k ∧
      ∀ (ι : Type) [Finite ι] (A : L.Sub ι), N.field A → i (𝓔.old A) = ulim 𝒰 fun n => ξ (N.act (z n) A) :=
  𝓔.exists_emb (ξ := Points.limit 𝒰 z ξ) fun _ _ _ a X => tendsto_nhds_unique (Points.tendsto_limit 𝒰 z ξ a X) ((h.tendsto a X).comp far)

end Enlargement
end SteinbergRankThree.Constants
