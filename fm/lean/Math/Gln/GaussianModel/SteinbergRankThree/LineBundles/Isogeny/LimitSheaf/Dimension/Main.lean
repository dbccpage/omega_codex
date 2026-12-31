import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.LimitSheaf.Dimension.OperatorModules
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.LimitSheaf.Dimension.Subquotient
noncomputable section
namespace SteinbergRankThree.Isogeny
open GaussianFoundations GaussianFoundations.Laurent Lin.Sub Function
variable {K : Lin} [Ranked K] [Complete K] [∀ (ι : Type) [Finite ι], ComplementedLattice (K.Sub ι)]

namespace OpDim
variable {M α ι κ : Type} [AddCommGroup M] [Module (Op K)ᵐᵒᵖ M] [Finite α] [Finite ι] [Finite κ] (f : M →ₗ[(Op K)ᵐᵒᵖ] α → Op K)

def flat : (ι → M) →ₗ[(Op K)ᵐᵒᵖ] ι × α → Op K := ⟨⟨fun v p => f (v p.1) p.2, by simp [funext_iff]⟩, by simp [funext_iff]⟩

def span (X : Submodule (Op K)ᵐᵒᵖ (ι → M)) : K.Sub (ι × α) := colSpan (X.map (flat f))

theorem span_le (X) : span f X ≤ (colSpan (LinearMap.range f)).right ι := gc_colSpan.l_le <| by
  rintro _ ⟨v, -, rfl⟩ a; exact mem_right.2 fun i => gc_colSpan.le_u_l (LinearMap.range f) ⟨v i, rfl⟩ a

variable {f} {g : (ι → M) →ₗ[(Op K)ᵐᵒᵖ] κ → M} {G : K.Map (ι × α) (κ × α)}

theorem span_map (h : flat f ∘ₗ g = colMap G ∘ₗ flat f) (X) : span f (Submodule.map g X) = G.image (span f X) := by
  rw [span, ← Submodule.map_comp, h, Submodule.map_comp, colSpan_map, span]

variable (i : Injective f)
include i

omit [Ranked K] [Complete K] [∀ (ι : Type) [Finite ι], ComplementedLattice (K.Sub ι)] [Finite α] [Finite ι] in
theorem flat_injective : Injective (flat (ι := ι) f) := fun _ _ e => funext fun j => i (funext fun a => congrFun e (j, a))

theorem rk_span (X : Submodule (Op K)ᵐᵒᵖ (ι → M)) : rk (span f X) = realDim X := by rw [span, rk_colSpan, realDim_map_of_injective (flat_injective i)]

theorem rk_range : rk (colSpan (LinearMap.range f)) = realDim (⊤ : Submodule (Op K)ᵐᵒᵖ M) := by rw [rk_colSpan, ← Submodule.map_top, realDim_map_of_injective i]

theorem span_top : span f ⊤ = (colSpan (LinearMap.range f)).right ι :=
  have := EmbedsInFiniteFree.of_injective f i; eq_of_le_of_rk_le (span_le ..) (by rw [rk_right, rk_range i, rk_span i, realDim_top_fun])

theorem span_inf (X Y : Submodule (Op K)ᵐᵒᵖ (ι → M)) : span f (X ⊓ Y) = span f X ⊓ span f Y := by
  simp only [span, Submodule.map_inf _ (flat_injective i), colSpan_inf]

theorem span_comap (h : flat f ∘ₗ g = colMap G ∘ₗ flat f) (X) :
    span f (Submodule.comap g X) = (colSpan (LinearMap.range f)).right ι ⊓ G.preimage (span f X) := by
  rw [← span_top i, span, span, span, ← colSpan_comap, ← colSpan_inf, Submodule.map_inf_eq_map_inf_comap, ← Submodule.comap_comp, ← h,
    Submodule.comap_comp, Submodule.comap_map_eq_of_injective (flat_injective i), top_inf_eq]

end OpDim

example [Scalars K] (A : Submodule (Op K)ᵐᵒᵖ (Bool → Op K)) : IsScalarTower ℂ (Op K)ᵐᵒᵖ A ∧ EmbedsInFiniteFree (Op K)ᵐᵒᵖ A ∧ FinDim A :=
  ⟨inferInstance, inferInstance, inferInstance⟩

open OpDim in
theorem realises [Scalars K] : Realises K (Op K)ᵐᵒᵖ := fun M _ _ _ _ ⟨α, _, g, j⟩ p => by
  obtain ⟨f, i⟩ : ∃ f : M →ₗ[(Op K)ᵐᵒᵖ] α → Op K, Injective f :=
    ⟨LinearMap.compLeft ⟨⟨MulOpposite.unop, fun _ _ => rfl⟩, fun _ _ => rfl⟩ α ∘ₗ g, MulOpposite.unop_injective.comp_left.comp j⟩
  let S : Subquot K α := ⟨⊥, colSpan (LinearMap.range f), bot_lt_iff_ne_bot.2 fun e => by simp [← rk_range i, e, rk_bot] at p⟩
  have bot {ι} [Finite ι] : S.bot.right ι = ⊥ := rk_eq_zero.1 (by rw [rk_right]; simp [S])
  have low {ι} [Finite ι] (X) : S.bot.right ι ≤ X := by simp [bot]
  have cut {ι} [Finite ι] (X) : S.induce ((colSpan (LinearMap.range f)).right ι ⊓ X) = S.induce X :=
    S.lift_inj.1 (by rw [S.lift_induce, S.lift_induce, inf_comm _ X, inf_assoc, inf_idem])
  have int {ι κ} [Finite ι] [Finite κ] (g : Mat ι κ) : flat f ∘ₗ g.linearMap _ = colMap (.ofMat (Subquot.mat α g)) ∘ₗ flat f :=
    LinearMap.ext fun v => funext fun q => by simpa [flat] using (g.app_natural (.mk' (f · q.2) (by simp)) v q.1).symm
  have complex {ι κ : Type} [Fintype ι] [Fintype κ] (A : Matrix κ ι ℂ) :
      ∃ G, flat f ∘ₗ matLin _ A = colMap G ∘ₗ flat f ∧ ∀ t, G (S.flat t) = S.flat (matAct A t) := by
    obtain ⟨F, -, h⟩ := exists_matMap (K := K) A
    exact ⟨F.left α, LinearMap.ext fun v => by ext; simp [flat, h], fun t => by simp only [flat_matAct, Lin.Map.left_apply, h]⟩
  refine ⟨⟨S.lin, .subquot S .refl, .mk' (fun X => S.induce (span f (ofModule.symm X))) (fun X Y => ?_) (fun g X => ?_) fun g X => ?_,
    fun X => ?_, fun A X => ?_, fun A X => ?_⟩⟩
  · rw [OrderIso.map_inf, span_inf i, S.induce_inf (low _)]
  · obtain ⟨X, rfl⟩ := ofModule.surjective X
    simp only [map_ofModule, OrderIso.symm_apply_apply, span_map (int g), Lin.Map.image_ofMat]; exact S.induce_map g (span_le f X)
  · obtain ⟨X, rfl⟩ := ofModule.surjective X
    simp only [comap_ofModule, OrderIso.symm_apply_apply, span_comap i (int g), Lin.Map.preimage_ofMat, cut, S.induce_comap g (low _)]
  · change rk (S.induce (span f X)) = _
    rw [S.rk_eq, S.lift_induce_of_le (low _) (span_le f X)]; simp [S, Subquot.size, rk_bot, rk_span i, rk_range i]
  · obtain ⟨G, h, k⟩ := complex A
    change S.induce (span f (X.map _)) = mapC A (S.induce (span f X))
    ext y; simp only [span_map h, S.mem_induce, Lin.Map.mem_image, mem_mapC]
    constructor
    · rintro ⟨t, ⟨x, m, e⟩, rfl⟩
      obtain ⟨s, rfl⟩ := S.mem_top_right.1 (span_le f X m)
      exact ⟨_, ⟨s, m, rfl⟩, by rw [← cls_matAct, S.flat_injective ((k s).symm.trans e)]⟩
    · rintro ⟨_, ⟨s, m, rfl⟩, rfl⟩; exact ⟨_, ⟨_, m, k s⟩, cls_matAct ..⟩
  · obtain ⟨G, h, k⟩ := complex A
    change S.induce (span f (X.comap _)) = comapC A (S.induce (span f X))
    ext y; obtain ⟨t, rfl⟩ := S.cls_surjective y
    simp only [span_comap i h, cut, mem_comapC, ← cls_matAct, S.cls_mem_induce, bot, sup_bot_eq, Lin.Map.mem_preimage, k]
