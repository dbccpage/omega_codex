import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ThickPoint.SpreadLaw.Main
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ThickPoint.ReductionRules.Main
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ThickPoint.SharpLaw.Main
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ThickPoint.Embedding.Main

namespace FormsAsCovers.Blur.Thick
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Grand Filter Topology FormsAsCovers.Blur.True

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] {β : Set (Diagonal.Label n)}

theorem exists_isSharp (two : 2 ≤ frank n) (𝓖 : Setting L n) (cell : β ∈ 𝓝 1) : ∃ μ : Law L n, μ.Within β ∧ μ.IsSharp 𝓖 :=
  Ladder.exists_isSharp 𝓖 two (ε := 4⁻¹ ^ (8 + 1) / 144) (by positivity) (fun _ m => (exists_isSpread two 𝓖 m).imp fun _ => .imp_right (Rules.isStout · 8)) cell

variable [NeZero (2 * frank n - 2)] {𝓖 : Setting L n} {𝔾 : Subgroup (GL (Fin n) 𝔸)} {V : Submodule ℚ (Grand.Test (Fin n) ℝ)} {stable : ∀ (g : 𝔾) (v : V), g.1 • v.1 ∈ V}
  {A : Set (Op (Sht (matrices L) n))} {M : HodgeModel (ground 𝓖) 𝓖 𝔾 V stable A} {Q : HodgeSquare M} {γ : ℕ → V}

theorem isThick (gen : Q.IsGenerated) (mem : ∀ i, (γ i).1 ∈ thetas n) (cell : β ∈ 𝓝 1) : (Q.square mem).IsThick (β ∩ Subtype.val ⁻¹' special n) ∧
    ∃ (E : Type) (_ : QuaternionForms.VField E) (z : Q.F →ₒ E), ∃ h ∈ β ∩ Subtype.val ⁻¹' special n, Q.pair.IsContact z h :=
  Embed.isThick (fun _ => exists_isSharp (by have := NeZero.ne (2 * frank n - 2); omega) 𝓖) gen mem cell

omit [NeZero (2 * frank n - 2)] in
theorem isThick_mono {S : Diagonal.Square L n} {β' : Set (Diagonal.Label n)} (l : β ⊆ β') : S.IsThick β → S.IsThick β'
  | ⟨t, p, c, q, h⟩ => ⟨t, p, c, q, h.mono fun _ h => h.trans (Diagonal.Square.length_mono l le_rfl le_rfl)⟩

end FormsAsCovers.Blur.Thick
