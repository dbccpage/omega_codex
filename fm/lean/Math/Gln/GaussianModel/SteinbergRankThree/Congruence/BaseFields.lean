import Gln.GaussianModel.SteinbergRankThree.Frames.ReaderField.Existence
import Gln.GaussianModel.SteinbergRankThree.ConstantExtension.SmallField.HardSeparating
import Gln.GaussianModel.SteinbergRankThree.ConstantExtension.SmallField.Main
import Gln.GaussianModel.SteinbergRankThree.ConstantExtension.SmallField.ThetaCode
import Gln.GaussianModel.SteinbergRankThree.ConstantExtension.ArtinMap
import Gln.GaussianModel.SteinbergRankThree.Labels.Main
import Gln.GaussianModel.SteinbergRankThree.Congruence.Readings

noncomputable section
namespace SteinbergRankThree.Join
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Maass Filter Constants.Small

variable [Datum]

structure Start (O : Origin) where
  S : O.Stretch
  Z : Flow
  N : Cover O.codes.Θ Z
  𝔽 : SmallField N
  𝔊 : Ground S (hyperfilter ℕ)
  r : 𝔊.deep.Rational 𝔽
  readers {S₀ : Surface 𝔊.K 𝔾 Lam.Point} : S₀.frames = Lam.frames 𝔊.K → Nonempty (GenericPointFieldData r.W 𝔽.action r.emb S₀)
  flat : IsFlat 𝔽
  lifts ⦃k K : Lin⦄ [Tensor k] [Complete k] [IsRich k] [Tensor K] (𝓔 : Enlargement 𝔽 k K) : Lifts 𝓔.act r.W (r.W.artin embE)
  readings : ExtensionsHaveReadings 𝔽.field
  strong : RankTwoForms.Hybrid.Strong 𝔽.field.lin

instance (O : Origin) : Nonempty O.Stretch :=
  have ⟨L, _, ⟨Λ⟩⟩ := HasLimits.out (hyperfilter ℕ) (fun _ => O.L) (fun n => n.succPNat) Nat.hyperfilter_le_atTop fun _ => by positivity
  ⟨_, Nat.succPNat, (tendsto_add_atTop_nat 1).mono_left Nat.hyperfilter_le_atTop, L, Λ⟩

theorem nonempty_start {O : Origin} (theta : ∀ t, RankTwoForms.finitary (O.codes.Θ.A t)) : Nonempty (Start O) := by
  obtain ⟨S⟩ : Nonempty O.Stretch := inferInstance
  obtain ⟨N, readers, arithmetic⟩ := ((O.hasLabels.eventually_nonempty_rational_readers S Nat.hyperfilter_le_atTop).and <| eventually_all.2 fun i : E →+* Motives.Qbar =>
    Constants.eventually_arithmetic (O.codes.factors i) O.codes.hasNumberFields fun _ => O.codes.ideleCode i).exists
  obtain ⟨𝔽, ⟨flat, lifts⟩, readers, readings, strong⟩ := ((frequently_lifts (RayClassTheory.primeDiv O.W (F := E)) theta).and_eventually <|
    readers.and <| (eventually_extensionsHaveReadings _).and (O.eventually_strong _)).exists
  obtain ⟨𝔊, r, -, readers⟩ := readers ∅ Set.countable_empty
  exact ⟨S, _, _, 𝔽, 𝔊, r, readers _, flat, lifts (arithmetic _ _ (r.isTrue _)) (r.isTrue _) r.isEuler, readings, strong⟩

end SteinbergRankThree.Join
