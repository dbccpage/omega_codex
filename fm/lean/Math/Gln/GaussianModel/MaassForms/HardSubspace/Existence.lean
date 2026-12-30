import Gln.GaussianModel.MaassForms.HardSubspace.Charges.Defs
import Gln.GaussianModel.MaassForms.HardSubspace.Permutations.Main
import Gln.GaussianModel.MaassForms.TwoLegs.Patterns.Existence
import Gln.GaussianModel.Foundations.Motives.Readings.Main
import Gln.GaussianModel.Foundations.Integers.Main
import Gln.GaussianModel.Foundations.Limit.Main
import Gln.GaussianModel.Foundations.Places.Main
import Gln.GaussianModel.Foundations.Sheaves.Main

namespace Maass.HardSubspace₂
open GaussianFoundations GaussianFoundations.Integers Filter

theorem halves {τ : Scale} {L : Lin} [World L] (𝓦 : Wide τ ℚ L) (v : L.M) (h : v + v = 0) : v = 0 := by
  have a := Adic.Admissible.const (τ := τ) (2⁻¹ : ℚ)
  obtain ⟨f, e⟩ : ∃ f : L.Map Unit Unit, f + f = 1 :=
    ⟨_, (𝓦.act_add (.unit τ) a a).symm.trans (by rw [← 𝓦.act_unit]; congr; ext; norm_num [Adic.asMatrix])⟩
  have : f (fun _ => v) + f (fun _ => v) = fun _ => v := congr($e fun _ => v)
  rw [← map_add, show ((fun _ => v) + fun _ => v : Unit → L.M) = 0 from funext fun _ => h, map_zero] at this
  exact (congrFun this ()).symm

theorem Separating.stretch {L L' : Lin} [World L] [World L'] {𝒰 e} (Λ : ModelUltralimit 𝒰 (fun _ => L) e L') (h : Separating (Neutral : Class L)) :
    Separating (Neutral : Class L') := by
  obtain ⟨c, p, h⟩ := h
  refine ⟨c, p, fun J ε q => (h J ε q).mono fun n h k g => ?_⟩
  obtain ⟨X, x, h⟩ := h k g
  obtain ⟨Y, t⟩ := Λ.exists_lim (X := fun _ => X) (.of_ht_le (C := 0) (.of_forall fun _ => ⟨x.1, by simp [x.2]⟩))
  have (m : ℕ) (g : Mat ((Fin m → Bool) × (Fin n → Bool)) ((Fin m → Bool) × (Fin n → Bool))) : moved Y g = moved X g := by
    rw [moved, moved, tendsto_nhds_unique ((Λ.to_map g (t.right _)).tendsto_excess₂ (t.right _)) tendsto_const_nhds]
  exact ⟨Y, t.neutral fun _ => x, by simpa only [this] using h⟩

theorem exists_model_hardSubspaces [HasSeparatingModel] : ∃ (τ : Scale) (L : Lin) (_ : World L) (_ : Integers.Large L) (W : AllFields τ L) (Θ : Integers.Theta L),
    Legs.HasPatterns L ∧ (∀ p, Θ.primes.div p = W.splitting.div p) ∧ HardSubspaces (constants L) := by
  obtain ⟨L, _, W, swaps, readings, sep, B, C, kurt⟩ := HasSeparatingModel.out
  obtain ⟨b, h⟩ := W.exists_theta swaps ⟨C, Motives.Fields.NumberFieldEmbedding.hasCharges B kurt⟩
  obtain ⟨L₀, _, ⟨Λ⟩⟩ := HasLimits.out (hyperfilter ℕ) (fun _ => L) (fun n => b n) Nat.hyperfilter_le_atTop (by simp)
  obtain ⟨Θ, e, -⟩ := h Λ fun _ => dvd_rfl
  obtain ⟨L₁, _, φ, -, large⟩ := largeExtensions.exists_large L₀ Θ.primes (Λ.hasSwaps_neutral fun _ => swaps)
  have := Motives.ChargedBitReadingsExist.limit Λ.toEquivariantLimit fun _ => readings
  refine ⟨_, L₁, _, large, (AllFields.stretch Λ fun _ => W).map φ, Θ.map φ.weak, Legs.hasPatterns_of_hasReadings φ.toEmb fun _ => φ.neutral_iff.2,
    fun p => congrArg (fun D => φ.div (D.div p)) e.symm, ?_⟩
  have hard : HardSubspaces (constants L₀) := Separating.hardSubspaces (sep.stretch Λ) (hasPackings le_rfl) (halves (AllFields.stretch Λ fun _ => W).rat)
  exact hard.map (φ.toFieldEmbedding.comp (constants L₀).incl) fun _ _ X => φ.neutral_iff.2 ((constants L₀).incl_mem X)

end Maass.HardSubspace₂
