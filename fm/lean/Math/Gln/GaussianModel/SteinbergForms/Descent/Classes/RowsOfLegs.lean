import Gln.GaussianModel.SteinbergForms.Legs.Defs
import Gln.GaussianModel.SteinbergForms.AbsoluteConstants.Defs
import Gln.GaussianModel.SteinbergRankThree.ConstantExtension.Points

noncomputable section
namespace SteinbergForms
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Maass Filter Topology
open SteinbergRankThree.Constants (Enlargement)

variable {L k k' K Ω : Lin} [World L] {Θ : Integers.Theta L} {Z : Flow} {N : Integers.Cover Θ Z} [Tensor k] [Tensor k'] [Tensor K] [Tensor Ω]

namespace Legs

variable (N) in
def GenericOver (C : SubField k) (ξ : PartialFieldEmb N.field k) : Prop :=
  ∀ ⦃ι : Type⦄ [Finite ι] ⦃A : L.Sub ι⦄ ⦃X⦄ (z), N.field A → C X → rk (ξ (N.act z A) ⊓ X) = rk (ξ A ⊓ X)

variable (N) in
def Successive (ξ : ℕ → PartialFieldEmb N.field k) : Prop := ∀ n, GenericOver N (⨆ i < n, (ξ i).range) (ξ n)

theorem GenericOver.mono {C C' : SubField k} {ξ} (h : GenericOver N C ξ) (l : C' ≤ C) : GenericOver N C' ξ := fun _ _ _ _ z a x => h z a (l x)

variable [Complete k]

theorem genericOver_of_emb (𝓔 : Enlargement N k K) (x : SitedFieldEmbedding K Ω) {ξ : PartialFieldEmb N.field Ω}
    (h : ∀ (ι : Type) [Finite ι] (A : L.Sub ι), N.field A → x (𝓔.old A) = ξ A) : GenericOver N (x.comp 𝓔.const).range ξ := by
  rintro ι _ A _ z a ⟨X, -, rfl⟩
  have := (x.comp (𝓔.act z)).rk_eq (𝓔.old A ⊓ 𝓔.const X) |>.trans (x.rk_eq _).symm
  simpa only [Hom.map_inf, SitedFieldEmbedding.comp_apply, 𝓔.act_original z a, 𝓔.act_const, h _ _ a, h _ _ (N.act.mem z a)] using this

variable (N k') in
structure Row (base : PartialFieldEmb (constants L) k) where
  emb : SitedFieldEmbedding k k'
  absolute : Absolute emb
  legs : ℕ → Legs N k'
  fst_eq (n) : (legs n).fst = (legs 0).fst
  fst_base {ι : Type} [Finite ι] {A : L.Sub ι} : Neutral A → (legs 0).fst A = emb (base A)
  generic : GenericOver N emb.range (legs 0).fst
  successive : Successive N fun n => (legs n).snd

@[simps] def ofOver [Integers.Large L] [IsRich k] [Complete K] {𝓔 : Enlargement N k K} {ξ : PartialFieldEmb N.field k} (h : 𝓔.Over ξ) : Legs N K where
  fst := 𝓔.const.compPartialFieldEmb ξ
  snd := 𝓔.old
  tendsto {_ _ X Y} x y := by
    have l : remote Z ≤ cocompact Z := (comap_mono atTop_le_cocompact).trans (comap_cocompact_le (by fun_prop))
    rw [inf_comm]
    exact ((h.tendsto y (ξ X)).mono_left l).congr fun z => by rw [inf_comm, ← ξ.map_inf x (N.act.mem z y), ξ.rk_eq (N.field.inf x (N.act.mem z y))]

variable (N) in
structure Tower where
  (k K₁ K : Lin)
  [tensor₀ : Tensor k]
  [complete₀ : Complete k]
  [isRich_base₂ : IsRich k]
  [tensor₁ : Tensor K₁]
  [complete₁ : Complete K₁]
  [tensor : Tensor K]
  [complete : Complete K]
  [rich : IsRich K]
  first : Enlargement N k K₁
  second : Enlargement N K₁ K
  point : second.Over first.old
  absolute : AbsoluteOver first.base

namespace Tower
attribute [instance] tensor₀ complete₀ isRich_base₂ tensor₁ complete₁ tensor complete rich
variable [Integers.Large L] (T : Tower N)

instance : IsRich T.K₁ := T.first.isRich_holds

def legs : Legs N T.K := ofOver T.point

end Tower
end Legs
end SteinbergForms
