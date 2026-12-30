import Gln.GaussianModel.SteinbergRankThree.ConstantExtension.SmallField.NeutralAutomorphism
import Gln.GaussianModel.SteinbergRankThree.Labels.AmbientField.Origin

noncomputable section
namespace SteinbergRankThree.Constants.Small
open GaussianFoundations GaussianFoundations.Galois Maass
open RankTwoForms (finitary)

theorem exists_theta {L : Lin} [World L] [HasCopies L] (Θ : Integers.Theta L) (s : Site) :
    ∃ Θ' : Integers.Theta L, Θ'.primes = Θ.primes ∧ ∀ t, On {s} (Θ'.A t) := by
  obtain ⟨T, n, -, p, o⟩ := RankTwoForms.exists_merge (fun r : ℚ => Θ.A r) Set.countable_empty (Set.notMem_empty s)
  have u : UniformContinuous fun t => turn T (Θ.A t) := (turnEmb p).isometry.uniformContinuous.comp Θ.uniformContinuous
  exact ⟨⟨Θ.primes, _, u, Θ.ht_le.imp fun _ h t => ⟨Bdl.turn n.1 (h t).1, (ht_turn p n (h t).1).trans_le (h t).2⟩,
    by simpa only [distAt_turn p n] using Θ.congruent, Θ.exists_ne.imp fun _ => .imp fun _ => (turnEmb p).isometry.injective.ne⟩, rfl,
    fun t => Rat.denseRange_cast.induction_on (p := fun t => On {s} (turn T (Θ.A t))) t ((On.closed _ _).preimage u.continuous) (by simpa using o)⟩

theorem exists_origin : ∃ O : Origin, ∀ t, finitary (O.codes.Θ.A t) := by
  obtain ⟨O⟩ : Nonempty Origin := inferInstance
  obtain ⟨Θ, e, o⟩ := exists_theta O.codes.Θ (Classical.arbitrary _)
  exact ⟨{ O with codes := { O.codes with Θ, primes_eq := e.trans O.codes.primes_eq } }, fun t => ⟨_, Set.finite_singleton _, o t⟩⟩

end SteinbergRankThree.Constants.Small
