import Gln.GaussianModel.RankTwo.SignComparison.FarClasses.LimitSolutions
import Gln.GaussianModel.RankTwo.SignComparison.FarClasses.FarModules
import Gln.GaussianModel.RankTwo.SignComparison.Twist.Main
import Gln.GaussianModel.RankTwo.Congruence.Main

namespace RankTwoForms.Same
open GaussianFoundations GaussianFoundations.Galois Maass Points Congruence Side Filter Real
open scoped RealInnerProductSpace

theorem frequently_hasFar (X : Stage) (diagonals : Descent.HasDiagonals X.S) (φ : Lattices.Form) :
    ∃ᶠ F in typicalFar X.W, F.IsFine ∧ ∃ (f : _) (good : F.IsGood X.R f), ∀ 𝔈 : Algebraic X.R X.Θ, 𝔈.HasFar X.Q φ.f φ.a 0 0 ∧
      ∀ (ρ : 𝔈.Reference good) (η : ∀ ξ, (huge good ξ).coeff.surf.Prim), (∀ ξ : LogLeg, ξ.2.2 = 0 → NearAt φ.f _ (η ξ)) →
        ∀ ν m, HasKnives ν → (∀ ξ : LogLeg, ξ.2.2 = 0 → m ≤ ⟪(ρ.hom ξ).prim ν, η ξ⟫) → 𝔈.HasFar X.Q φ.f φ.a ν m := by
  have := X.swaps
  obtain ⟨j, ready⟩ := Heights.typical_ready X.Q X.R X.same X.moves
  refine ((Integers.reduces X.R X.Q X.same X.moves X.finite X.part).out.and_eventually
    (ready.and (Fibre.typical_hasPairs X.Q X.R j X.same X.moves))).mono fun F ⟨⟨_, fine, reduces⟩, ready, pairs⟩ => ?_
  obtain ⟨𝒢, -, 𝒜, h⟩ := ready fine
  obtain ⟨𝓒, frames, models⟩ := reduces _ 𝒜.good.embeds
  have types : (𝒜.withFrames (h.fits one_pos).frames).HasTypes X.R φ := (pairs 𝒜 (h.fits one_pos) frames models φ).hasTypes _
    ((Points.Main.typical X.R X.Q X.same X.moves).mono fun _ t f g => (t f g.embeds).fits) fun _ => rfl
  refine ⟨fine, _, 𝒜.good, fun 𝔈 => ⟨?_, fun ρ η near ν m cuttingBlockFilter low => ?_⟩⟩ <;> refine Compares.hasFar X.Q ?_ X.same diagonals (h.hasSharp X.same) types
  · exact compares_zero
  obtain ⟨C, lip⟩ := φ.lipschitz
  obtain ⟨C, twists⟩ := Twist.hasTwists h φ.f ⟨lip.continuous.measurable, ⟨C, lip.abs_le⟩, φ.mean⟩
  refine compares (e := fun ξ => (ρ.hom ξ).emb) (C := C) cuttingBlockFilter (fun Z => by simpa only [Heights.Thick.near_apply] using ρ.old Z)
    ((twists.and eventually_mem_nhdsWithin).mono fun c ⟨twists, (_ : 0 < c)⟩ 𝒦 big => ?_)
  filter_upwards [twists 𝒦 big] with k h t z a w w0 K B on values
  have s0 := pow_pos (one_pos.trans_le (𝒦.one_le k)) 2; have := K.pos.1
  refine ⟨_, ?_, h (𝒦.logLeg k t) (exp_log s0) _ (near _ z) _ (ρ.hom _) a _ K B on values⟩
  rw [LinearIsometry.map_smul, real_inner_smul_left]
  exact le_of_le_of_eq (by gcongr; exact low _ z) (congrArg (K.σ * · * _) (exp_log s0).symm)

end RankTwoForms.Same
