import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.ProductOfSurfaces.FamilyMaps
import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.ProductOfSurfaces.Transfer.IntersectionNumbers

noncomputable section
namespace RankTwoForms.Hybrid
open GaussianFoundations GaussianFoundations.Galois Maass Maass.Varieties
variable {Ω Ω' : Lin} [Tensor Ω] [Tensor Ω'] [Complete Ω] [Complete Ω'] {ι ι' κ : Type} [Fintype ι] [Fintype ι'] [Nonempty κ]
  {V : Variety Ω ι} {V' : Variety Ω' ι'} {l : κ → ι} {r : κ → ι'} {σ : PartialFieldEmb V.field Ω'}

theorem Transfer.nonempty_arrow {𝓕 : Varieties (fun _ : ℕ => Ω) ι} {𝓖 : Varieties (fun _ : ℕ => Ω') ι'} {φ} (e : Transfer 𝓕 𝓖 l r)
    (h : ∀ X : ℕ → _, (fun n => φ (X n)) = e.sys X) : Nonempty (Arrow 𝓕 𝓖 φ l r) := by
  classical
  have := ‹Nonempty κ›.map l; have := ‹Nonempty κ›.map r; have := Fintype.ofInjective l e.left
  have coe (ξ : 𝓕.Cl) : SymmetricAlgebra.lift e.linear ξ = e.linear ξ := SymmetricAlgebra.lift_ι_apply ..
  refine ⟨SymmetricAlgebra.lift e.linear, e.left, e.right, fun x => h _ ▸ e.rational x, fun x => h _ ▸ e.deg x.over, fun x _ => h _ ▸ e.other x.over,
    fun x => by rw [h, coe, e.linear_cls x], fun a => (coe _).trans (e.linear_ruling a), fun o => (coe _).trans (e.linear_other o),
    fun p x y => by simpa only [h] using e.precedes p x y, fun {ξ c m} p eq => num_nonneg_iff.1 ?_ m, fun {c c'} eq => ?_⟩
  · obtain ⟨X, Y, x, y, rfl⟩ := exists_cls_sub_cls ξ
    rw [← eq, coe, map_sub, e.linear_cls x, e.linear_cls y, sub_nonneg]
    exact num_le_iff.2 fun _ => (e.precedes (precedes_of_cls_le x y (sub_nonneg.1 p)) x y).inter_le (e.rational x) (e.rational y)
  · rw [rest_eq 𝓖 (Finset.univ.image r)ᶜ (by simp), rest_eq 𝓕 (Finset.univ.image l)ᶜ (by simp), mul_comm c, mul_comm c']
    simpa only [← number_num, map_mul, map_prod, eq] using e.number_lift c

@[irreducible] def Morphism.arrow (h : Morphism V V' l r σ) (u) (φ) (e : ∀ X, φ X = X.map σ.toPPoint) : Arrow (V.family.scale u) (V'.family.scale u) φ l r :=
  (Transfer.nonempty_arrow (𝓕 := V.family.scale u) (𝓖 := V'.family.scale u) ⟨fun _ => σ, fun _ => h, rfl, rfl⟩ fun _ => funext fun _ => e _).some

end RankTwoForms.Hybrid
