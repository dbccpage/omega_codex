import Gln.GaussianModel.MaassForms.RemoteFields.Depth.Basic
import Gln.GaussianModel.MaassForms.RemoteFields.Depth.GeneratedField
import Gln.GaussianModel.MaassForms.RichFields.Point
import Gln.GaussianModel.MaassForms.RichFields.UltraproductSubfields
import Gln.GaussianModel.MaassForms.RichFields.SubfieldConstants
import Gln.GaussianModel.MaassForms.RichFields.AmbientField

noncomputable section
namespace Maass.Remote
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Places GaussianFoundations.Integers GaussianFoundations.Nullstellensatz.Constants Lin.Sub Filter Topology
variable {K L Ω : Lin} [Tensor K] [Tensor Ω] [World L] [Sheaves L] [Places L] {I ι : Type} [Finite ι]

theorem Depth.point_turn {k : SubField K} (ρ : Point K Ω) (σ : PartialFieldEmb k Ω) (e : ∀ {ι : Type} [Finite ι] (X : K.Sub ι), σ X = ρ X) {Θ} (m : k Θ)
    (p : IsPacking Θ) (X : K.Sub ι) : ρ (turn Θ X) = turn (ρ Θ) (ρ X) := by
  have keeps {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) {R} (m : k R) : Reduction.Keeps ρ.toSpec f R := by
    rw [Reduction.Keeps, ← e, ← σ.map_map f m, σ.rk_eq (k.map m)]
  have a := p.along ι
  rw [show packBase Θ = ⊤ from rk_eq_card.1 (by simp [p.rk_base])] at a
  have n := k.toClass.packAlong (κ := ι) m
  have q : ρ (packAlong ι Θ) = packAlong ι (ρ Θ) := by obtain ⟨Θ, rfl⟩ := k.exists_incl m; simpa [e] using σ.toSitedFieldEmbedding.map_packAlong (κ := ι) (Φ := Θ)
  have := (keeps .fst n).relImage (X := X.left Unit) (keeps .snd n) (fun x h => by rw [(a.zero_iff (x := x) (y := 0) (by simpa using h)).2 rfl]; exact zero_mem _)
    fun x _ => let ⟨y, h⟩ := (a.source x).2 (by simp); ⟨_, h, by simp⟩
  simpa only [turn, pack, relImage, q, Lax.map_left, inf_comm] using this

namespace IsReduction
variable {𝒱 : Ultrafilter I} {v : I → L.Place} {a : I → ℝ} {l : Filter ℝ} [l.NeBot] {red : Point (FieldUltrapower 𝒱 L) Ω} (r : IsReduction v a l red)

def const : PartialFieldEmb ((constants L).upow 𝒱) Ω := (red.toPPoint _).toPartialFieldEmb <| by
  rintro _ _ _ _ ⟨X, _, x, rfl⟩ ⟨Y, _, y, rfl⟩
  have := r (.fst + .snd) fun i => (X i).prod (Y i)
  simp only [rkAt_neutral _ _ _ (Class.prod _ (x _) (y _)), ultralimit_prod₂, Lax.map_prod, ← Lin.Sub.sup_eq_map,
    (tendsto_rk_ultralimit 𝒱 fun i => X i ⊔ Y i).limUnder_eq, tendsto_const_nhds_iff, ultralimit_sup] at this
  exact this.le

@[simp] theorem const_apply (X : (FieldUltrapower 𝒱 L).Sub ι) : r.const X = red X := rfl

variable (s : (Neutral : Class L).HasSwaps)
include s

theorem rich_const : r.const.range.Rich := ((SubField.Rich.of_hasSwaps (hasPackings le_rfl) s le_rfl).upow 𝒱).range _

theorem reduction_mem_overfield (X : (FieldUltrapower 𝒱 L).Sub ι) : old r.const.range (red X) := exchangeable_of_dist_turn_perm_lt fun g ε p => by
  obtain ⟨Θ, m, -, k, d⟩ := (SubField.Swaps.of_hasSwaps (k := constants L) (F := ⊤) s).upow 𝒱 g ∅ Set.countable_empty (by simp) (X := X) (by simp) ε p
  exact ⟨red Θ, ⟨Θ, m, rfl⟩, by rw [← Depth.point_turn red r.const r.const_apply m k, ← red.map_perm]; exact (red.dist_le ..).trans_lt d⟩

theorem exchangeable_eq_top_of_generates (g : Depth.Generates red) : old r.const.range = ⊤ := g _ fun _ _ => r.reduction_mem_overfield s

end IsReduction
end Maass.Remote
