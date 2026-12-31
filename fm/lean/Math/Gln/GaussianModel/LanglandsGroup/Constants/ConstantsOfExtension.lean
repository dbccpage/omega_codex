import Gln.GaussianModel.Foundations.Integers.Basic
import Gln.GaussianModel.Foundations.LargeExtensions.Existence.Main
import Gln.GaussianModel.Foundations.LargeExtensions.TransferFromExtension
import Gln.GaussianModel.Foundations.Limit.Main
import Gln.GaussianModel.Foundations.Galois.SplittingField
import Gln.GaussianModel.MaassForms.RichFields.UltraproductSubfields
import Gln.GaussianModel.MaassForms.RichFields.Subfield

namespace LanglandsGroupTheory.Constants
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Maass Filter

variable {K L : Lin} [Tensor K] [World L] [HasCopies L] {F : SubField K}

theorem exists_constants (Θ : Integers.Theta L) {𝒰 : Ultrafilter ℕ} (le : (𝒰 : Filter ℕ) ≤ atTop) (ξ : PartialFieldEmb F L)
    (neutral : ∀ ⦃ι : Type⦄ [Finite ι] ⦃X : K.Sub ι⦄, F X → Neutral (ξ X)) :
    ∃ (L' : Lin) (_ : World L') (_ : Integers.Large L') (φ : Ext L L') (σ : PartialFieldEmb (F.upow 𝒰) L'), φ.KeepsSlopes ∧
      ∀ ⦃ι : Type⦄ [Finite ι], (∀ X : (FieldUltrapower 𝒰 K).Sub ι, F.upow 𝒰 X → Neutral (σ X)) ∧ ∀ X : K.Sub ι, F X → σ (udiag 𝒰 K X) = φ (ξ X) := by
  obtain ⟨L₁, _, ⟨Λ⟩⟩ := HasLimits.out 𝒰 (fun _ => L) (fun _ => 1) le fun _ => one_pos
  obtain ⟨δ, keeps, -, diag⟩ := Λ.exists_ext
  obtain ⟨L', _, ψ, keeps', _⟩ := Large.exists_large (δ.weak.primes Θ.primes) (Λ.hasSwaps_neutral fun _ => HasCopies.swaps)
  let m : Matching (FieldUltrapower 𝒰 K) L₁ :=
    { Rel Y Y' := ∃ X : ℕ → K.Sub _, (∀ n, F (X n)) ∧ ulim 𝒰 X = Y ∧ Λ.To (fun n => ξ (X n)) Y'
      top := ⟨fun _ => ⊤, fun _ => F.top, by simp, by simpa using Λ.to_top⟩
      inf := by
        rintro _ _ _ _ _ _ ⟨X, x, rfl, s⟩ ⟨Y, y, rfl, t⟩
        exact ⟨_, fun n => F.inf (x n) (y n), ultralimit_inf X Y, by simpa [x, y] using Λ.to_inf s t⟩
      map := by
        rintro _ _ _ _ f _ _ ⟨X, x, rfl, s⟩
        exact ⟨_, fun n => F.map (x n), ultralimit_map₂ X f, by simpa [x] using Λ.to_map f s⟩
      comap := by
        rintro _ _ _ _ f _ _ ⟨X, x, rfl, s⟩
        exact ⟨_, fun n => F.comap (x n), ultralimit_comap X f, by simpa [x] using Λ.to_comap f s⟩
      rk_eq := by
        rintro _ _ _ _ ⟨X, x, rfl, s⟩
        exact tendsto_nhds_unique (Λ.tendsto_rk s) (by simpa [x] using tendsto_rk_ultralimit 𝒰 X) }
  obtain ⟨P, σ, h⟩ := exists_partialFieldEmbedding m <| by
    rintro _ _ g _ _ ⟨X, x, rfl, s⟩
    exact ⟨_, fun n => F.perm_mem g (x n), ultralimit_perm X g, by simpa [ξ.map_perm g (x _)] using Λ.to_perm g s⟩
  have mem ⦃ι : Type⦄ [Finite ι] ⦃X : (FieldUltrapower 𝒰 K).Sub ι⦄ (x : F.upow 𝒰 X) : P X ∧ Neutral (σ X) := by
    obtain ⟨X, -, x, rfl⟩ := x
    obtain ⟨Y, t⟩ := Λ.exists_lim (X := fun n => ξ (X n)) fun ε e =>
      ⟨0, .of_forall fun n => ⟨_, (neutral (x n)).1, by simpa using e.le, by simp [(neutral (x n)).2]⟩⟩
    exact (h ⟨X, x, rfl, t⟩).imp_right fun (e : σ _ = Y) => e ▸ t.neutral fun n => neutral (x n)
  exact ⟨L', _, ‹_›, ψ.comp δ, ψ.toFieldEmbedding.compPartialFieldEmb (σ.restrict fun _ _ _ x => (mem x).1), (keeps'.comp keeps).slopes, fun _ _ =>
    ⟨fun _ x => ψ.neutral_iff.2 (mem x).2, fun X x => congrArg (ψ ·) (h ⟨fun _ => X, fun _ => x, rfl, diag _⟩).2⟩⟩

end LanglandsGroupTheory.Constants
