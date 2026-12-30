import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.Motives.Readings
import Gln.GaussianModel.SteinbergRankThree.ConstantExtension.Statement
import Gln.GaussianModel.Foundations.Integers.Main

namespace SteinbergRankThree.Full
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers GaussianFoundations.Motives SteinbergRankThree.Constants

variable {L L' k K M : Lin} [World L] [World L'] [Tensor k] [Complete k] [Tensor K] [Tensor M] {Θ : Integers.Theta L} {Θ' : Integers.Theta L'}
  {Z Z' : Flow} {N : Cover Θ Z} {N' : Cover Θ' Z'}

theorem neutral_of_act [HasCopies L] {ι : Type} [Finite ι] {X : L.Sub ι} (m : N.field X) (fixed : ∀ z, N.act z X = X) : Neutral X := by
  obtain ⟨_, _, _, _, ⟨R⟩⟩ := CoversAreCurves.out N
  exact R.ext.neutral_iff.1 (R.curve.C.neutral (Rigid.const_of_fixed (R.alg m) fun _ => by rw [R.tr_ext m, fixed]))

theorem _root_.SteinbergRankThree.Constants.Lift.hasReadings [HasReadings L] [HasCopies L'] {𝓔 : Enlargement N k K} {m : SitedFieldEmbedding K M} (𝓛 : Lift 𝓔 m N') :
    HasReadings L' :=
  hasReadings_of_constants (push 𝓔.base (𝓛.emb.comp (𝓛.base.comp 𝓔.const))) fun {_ _ X} _ =>
    neutral_of_act (X := 𝓛.emb (𝓛.base (𝓔.const (𝓔.base X)))) (𝓛.mem _) fun z => by rw [𝓛.act_emb, 𝓛.act_base, 𝓔.act_const]

end SteinbergRankThree.Full
