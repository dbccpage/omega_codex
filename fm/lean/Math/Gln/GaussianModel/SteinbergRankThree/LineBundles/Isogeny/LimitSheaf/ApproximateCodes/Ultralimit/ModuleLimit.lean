import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.LimitSheaf.Dimension.OperatorModules
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.FlatSheaves.ModuleLength.Ultralimit
noncomputable section
namespace SteinbergRankThree.Isogeny.Limit
open GaussianFoundations GaussianFoundations.Laurent Filter
open LinearMap (funLeft)
variable {I R : Type} [Ring R] [Algebra ℂ R] [HasDim R] {M : I → Type} [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)] [∀ i, Module ℂ (M i)]
  [∀ i, IsScalarTower ℂ R (M i)]

variable (R M) in
structure ModLimit (𝒰 : Filter I) (S W : Type) [Ring S] [Algebra ℂ S] [HasDim S] [AddCommGroup W] [Module S W] [Module ℂ W] [IsScalarTower ℂ S W] where
  lim {α : Type} [Finite α] : (∀ i, Submodule R (α → M i)) → Submodule S (α → W)
  lim_top {α : Type} [Finite α] : lim (α := α) (fun _ => ⊤) = ⊤
  lim_bot {α : Type} [Finite α] : lim (α := α) (fun _ => ⊥) = ⊥
  lim_inf {α : Type} [Finite α] (X Y : ∀ i, Submodule R (α → M i)) : lim (fun i => X i ⊓ Y i) = lim X ⊓ lim Y
  lim_sup {α : Type} [Finite α] (X Y : ∀ i, Submodule R (α → M i)) : lim (fun i => X i ⊔ Y i) = lim X ⊔ lim Y
  lim_iInf {α β : Type} [Finite α] [Finite β] (X : ∀ i, β → Submodule R (α → M i)) : lim (fun i => ⨅ b, X i b) = ⨅ b, lim (X · b)
  lim_map {α β : Type} [Finite α] [Finite β] (k : β → α) (X : ∀ i, Submodule R (α → M i)) :
    lim (fun i => (X i).map (funLeft R (M i) k)) = (lim X).map (funLeft S W k)
  lim_comap {α β : Type} [Finite α] [Finite β] (k : α → β) (X : ∀ i, Submodule R (α → M i)) :
    lim (fun i => (X i).comap (funLeft R (M i) k)) = (lim X).comap (funLeft S W k)
  lim_matrix {α β : Type} [Fintype α] [Fintype β] (A : Matrix α β ℂ) (X : ∀ i, Submodule R (α → M i)) :
    lim (fun i => (X i).comap (matLin R A)) = (lim X).comap (matLin S A)
  excess_le {α : Type} [Finite α] {X Y : ∀ i, Submodule R (α → M i)} {b : ℝ} :
    (∀ᶠ i in 𝒰, excess (X i) (Y i) ≤ b * realDim (⊤ : Submodule R (M i))) → excess (lim X) (lim Y) ≤ b
  strict {α : Type} [Finite α] {X Y : ∀ i, Submodule R (α → M i)} : excess (lim X) (lim Y) ≤ 0 → lim X ≤ lim Y
  excess_iInf {α β : Type} [Finite α] [Nonempty β] {X : β → ∀ i, Submodule R (α → M i)} {r : ℝ} : Directed (· ≥ ·) (fun b => lim (X b)) →
    (∀ b, excess ⊤ (lim (X b)) ≤ r) → excess ⊤ (⨅ b, lim (X b)) ≤ r
attribute [simp] ModLimit.lim_top ModLimit.lim_bot ModLimit.lim_inf ModLimit.lim_sup ModLimit.lim_iInf ModLimit.lim_map ModLimit.lim_comap

theorem exists_modLimit {K : Lin} [Ranked K] (h : Realises K R) (𝒰 : Ultrafilter I) [Unbounded (𝒰 : Filter I)] [∀ i, EmbedsInFiniteFree R (M i)]
    (p : ∀ i, 0 < realDim (⊤ : Submodule R (M i))) :
    ∃ (L : Lin) (_ : Ranked L) (_ : Complete L) (_ : Scalars L) (_ : HasCompl L), Derived K L ∧ Nonempty (ModLimit R M 𝒰 (Op L)ᵐᵒᵖ (Op L)) := by
  have ρ i := (h (M i) (p i)).some
  obtain ⟨L, _, ⟨Λ⟩⟩ := Ultra.exists 𝒰 fun i => (ρ i).L
  obtain ⟨_, k⟩ := Layers.exists_keepsScalars Λ
  have := Λ.complete
  have : ∀ (ι : Type) [Finite ι], ComplementedLattice (L.Sub ι) := Layers.hasCompl_lim Λ fun i => (ρ i).hasCompl
  refine ⟨L, _, ‹_›, ‹_›, this, .ultra (fun i => (ρ i).derived) Λ, ⟨fun X => columnsOf (Λ.lim fun i => (ρ i).sub (X i)), by simp, by simp, by simp, by simp,
    fun X => ?_, fun j X => ?_, fun j X => ?_, fun A X => ?_, fun l => ?_, fun l => ?_, fun d l => ?_⟩⟩
  · simp only [Realisation.sub_iInf]
    rw [Λ.lim_inter fun _ => trivial, Maass.inter_eq_iInf, columnsOf_iInf]
  · simp only [Realisation.sub_map_funLeft]
    rw [Λ.lim_map _ trivial, columnsOf_map]; congr 1; exact LinearMap.ext fun x => Mat.pull_app j x
  · simp only [Realisation.sub_comap_funLeft]
    rw [Λ.lim_comap _ trivial, columnsOf_comap]; congr 1; exact LinearMap.ext fun x => Mat.pull_app j x
  · simp only [Realisation.sub_comapC, k.lim_comapC, columnsOf_comapC]
  · rw [excess_columnsOf]
    exact le_of_tendsto (Λ.tendsto_excess₂ _ _) (l.mono fun i l => by rwa [Realisation.excess_sub_eq_div, div_le_iff₀ (p i)])
  · rw [excess_columnsOf] at l
    exact columnsOf_mono (excess_eq_zero₂.1 (l.antisymm (exc_nonneg ..)))
  · simp only [← columnsOf_iInf, ← columnsOf_top, excess_columnsOf] at l ⊢
    exact Maass.excess_iInf_le₂ (by simpa [Directed] using d) l

namespace ModLimit
variable {S W α β : Type} [Ring S] [Algebra ℂ S] [HasDim S] [AddCommGroup W] [Module S W] [Module ℂ W] [IsScalarTower ℂ S W] {𝒰 : Filter I}
  (Λ : ModLimit R M 𝒰 S W) [Finite α] {X Y : ∀ i, Submodule R (α → M i)}

theorem le_of_near (h : ∀ ε > 0, ∀ᶠ i in 𝒰, excess (X i) (Y i) ≤ ε * realDim (⊤ : Submodule R (M i))) : Λ.lim X ≤ Λ.lim Y :=
  Λ.strict (le_of_forall_gt_imp_ge_of_dense fun ε p => Λ.excess_le (h ε p))

theorem mono (h : ∀ i, X i ≤ Y i) : Λ.lim X ≤ Λ.lim Y := by
  rw [← inf_eq_left, ← Λ.lim_inf]; simp only [inf_eq_left.2 (h _)]
