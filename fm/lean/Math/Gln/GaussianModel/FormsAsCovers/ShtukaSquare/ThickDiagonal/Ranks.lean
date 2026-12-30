import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ThickDiagonal.Defs
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Smooth.Ideals

namespace FormsAsCovers.Blur.Diagonal.Square
open Grand GaussianFoundations Filter Topology Image

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] (S : Square L n)

abbrev whole : Space₂ S.sec := ⟨S.Λ, S.G, S.Amb, S.Γ, S.smul_mem, S.finite⟩

def IsGeneric (N : Space₂ S.sec) : Prop := ∀ ⦃𝔞 𝔟 : Gens S.R⦄, 𝔞 ⊆ .all S.sec → 𝔟 ⊆ .all S.sec → ∀ D : ℝ × ℝ,
  Tendsto (fun b => (S.whole.excess 𝔞 𝔟 (D.1, b)).toReal / b ^ S.d) atTop (𝓝 (N.excess 𝔞 𝔟 D).toReal)

end FormsAsCovers.Blur.Diagonal.Square
